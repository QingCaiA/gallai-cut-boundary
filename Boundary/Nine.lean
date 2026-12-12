import Boundary.Profile

namespace Boundary

private theorem facts {n r b p q : ℕ} (h : Profile 4 n r b p q) :
    0 < n ∧ (n = 1 → r = 0 ∧ b = 0) ∧ (p = 0 → r = 0) ∧ (q = 0 → b = 0) := by
  induction h with
  | leaf => simp
  | join i j _ _ _ _ ih₁ ih₂ =>
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro hp
      rw [ih₁.2.2.1 (by omega), ih₂.2.2.1 (by omega), show i = 0 by omega]
      simp
    · intro hq
      rw [ih₁.2.2.2 (by omega), ih₂.2.2.2 (by omega), show j = 0 by omega]
      simp

/-- At a block larger than four, expose the cut and retain the larger child.
If exactly two cuts must pay two positive budgets, the root exhausts one. -/
private theorem expose {n r b p q : ℕ} (h : Profile 4 n r b p q) (hn : 4 < n) :
    ∃ x y a c u v : ℕ, 0 < x ∧ x ≤ y ∧ x+y = n ∧ Profile 4 y a c u v ∧
      u+v+1 ≤ p+q ∧
      ((a + 2*(x*y) ≤ r ∧ c ≤ b) ∨ (a ≤ r ∧ c + 2*(x*y) ≤ b)) ∧
      (x = 1 → (a + 2*(x*y) = r ∧ c = b) ∨ (a = r ∧ c + 2*(x*y) = b)) ∧
      (p+q ≤ 2 → 0 < r → 0 < b → 2*(x*y) = r ∨ 2*(x*y) = b) := by
  cases h with
  | leaf => omega
  | @join x y r b p q s d u v i j one limit left right =>
    have hx := facts left
    have hy := facts right
    have h₁ : i = 1 ∧ j = 0 ∨ i = 0 ∧ j = 1 := by omega
    by_cases hxy : x ≤ y
    · refine ⟨x, y, s, d, u, v, hx.1, hxy, rfl, right, ?_⟩
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [one_mul, zero_mul] <;> omega
    · refine ⟨y, x, r, b, p, q, hy.1, by omega, by omega, left, ?_⟩
      rw [Nat.mul_comm y x]
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [one_mul, zero_mul] <;> omega

private theorem largeChild {n r b p q : ℕ} (h : Profile 4 n r b p q) (hn : 4 < n) :
    2*n ≤ r+2 ∨ 2*n ≤ b+2 := by
  obtain ⟨x, y, _, _, _, _, hx, hxy, hs, _, _, cost, _⟩ := expose h hn
  have hy : 1 ≤ y := by omega
  have : n ≤ x*y+1 := by nlinarith
  omega

private theorem seven {r b p q : ℕ} (h : Profile 4 7 r b p q) (hr : r ≤ 6) (hb : b ≤ 20) :
    False := by
  obtain ⟨x, y, _, _, _, _, hx, hxy, hs, child, _, cost, _⟩ := expose h (by decide)
  have h₁ : (x = 1 ∧ y = 6) ∨ (x = 2 ∧ y = 5) ∨ (x = 3 ∧ y = 4) := by omega
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := largeChild child (by decide)
    omega
  · have := largeChild child (by decide)
    omega
  · omega

private theorem eight {r b p q : ℕ} (h : Profile 4 8 r b p q) (ht : p+q ≤ 2)
    (sizes : (r = 18 ∧ b = 20) ∨ (r = 34 ∧ b = 4)) : False := by
  obtain ⟨x, y, _, _, _, _, hx, hxy, hs, _, _, _, _, exactCut⟩ := expose h (by decide)
  have cut := exactCut ht (by omega) (by omega)
  have h₁ : (x = 1 ∧ y = 7) ∨ (x = 2 ∧ y = 6) ∨ (x = 3 ∧ y = 5) ∨
      (x = 4 ∧ y = 4) := by omega
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- Budgets 17 and 10 on nine vertices, all other budgets at most 3. -/
theorem nine {p q : ℕ} (h : Profile 4 9 34 20 p q) (ht : p+q ≤ 3) : False := by
  obtain ⟨x, y, _, _, _, _, hx, hxy, hs, child, count, cost, one, _⟩ := expose h (by decide)
  have h₁ : (x = 1 ∧ y = 8) ∨ (x = 2 ∧ y = 7) ∨ (x = 3 ∧ y = 6) ∨
      (x = 4 ∧ y = 5) := by omega
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact eight child (by omega) (by omega)
  · exact seven child (by omega) (by omega)
  · omega
  · omega

end Boundary
