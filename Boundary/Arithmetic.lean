import Boundary.Basic

/-! Arithmetic for four-block witnesses at all orders at least ten. -/
namespace Boundary

def NonFactor (n r : ℕ) : Prop :=
  ∀ x ∈ Finset.range (n+1), ∀ y ∈ Finset.range (n+1), x+y ≤ n → x*y ≠ r

def MissRoot (n r : ℕ) : Prop :=
  ∀ x : ℕ, ∀ y : ℕ, x+y = n → x*y ≠ r

def Blocked (n m r b : ℕ) : Prop :=
  (NonFactor n r ∧ NonFactor n b) ∨
  (m < n ∧ 2*m^2 < r ∧ 2*m^2 < b ∧ MissRoot n r ∧ MissRoot n b)

/-- There is no root product strictly between consecutive values of
the cut size at the two integers u and u+1 on the rising half. -/
private theorem gap {n r : ℕ} (u v : ℕ) (hn : n = u + v + 1) (hu : u ≤ v)
    (h₁ : u * (v + 1) < r) (h₂ : r < (u + 1) * v) : MissRoot n r := by
  intro x y hs he
  have hx : u + 1 ≤ x := by
    by_contra hl
    have hxu : x ≤ u := by omega
    have huy : u ≤ y := by omega
    nlinarith [mul_le_mul_of_nonneg_right hxu (Nat.zero_le (y-u)), Nat.sub_add_cancel huy, congrArg (fun z => u * z) (hs.trans hn)]
  have hy : u + 1 ≤ y := by
    by_contra hl
    have hyu : y ≤ u := by omega
    have hux : u ≤ x := by omega
    nlinarith [mul_le_mul_of_nonneg_right hyu (Nat.zero_le (x-u)), Nat.sub_add_cancel hux, congrArg (fun z => u * z) (hs.trans hn)]
  nlinarith [Nat.zero_le ((x - (u + 1)) * (y - (u + 1))), Nat.sub_add_cancel hx, Nat.sub_add_cancel hy,
    congrArg (fun z => (u + 1) * z) (hs.trans hn)]

private def HasBlocks (n : ℕ) : Prop :=
  ∃ a b d e : ℕ, 0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < e ∧ a+b+d+e = n ∧
    Blocked n (max (max a b) (max d e)) (a*b+b*d+d*e) (a*d+a*e+b*e)

private theorem small {n : ℕ} (h : 10 ≤ n) (hn : n < 24) : HasBlocks n := by
  have cases : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨1, 1, 3, 5, by decide, by decide, by decide, by decide, rfl, Or.inl ?_⟩
    unfold NonFactor
    decide +kernel
  · refine ⟨1, 1, 5, 4, by decide, by decide, by decide, by decide, rfl, Or.inl ?_⟩
    unfold NonFactor
    decide +kernel
  · refine ⟨1, 1, 7, 3, by decide, by decide, by decide, by decide, rfl, Or.inl ?_⟩
    unfold NonFactor
    decide +kernel
  · refine ⟨1, 7, 3, 2, by decide, by decide, by decide, by decide, rfl, Or.inl ?_⟩
    unfold NonFactor
    decide +kernel
  · refine ⟨1, 1, 5, 7, by decide, by decide, by decide, by decide, rfl, Or.inl ?_⟩
    unfold NonFactor
    decide +kernel
  · refine ⟨1, 1, 3, 10, by decide, by decide, by decide, by decide, rfl, Or.inl ?_⟩
    unfold NonFactor
    decide +kernel
  · refine ⟨1, 1, 5, 9, by decide, by decide, by decide, by decide, rfl, Or.inl ?_⟩
    unfold NonFactor
    decide +kernel
  · refine ⟨1, 3, 2, 11, by decide, by decide, by decide, by decide, rfl, Or.inl ?_⟩
    unfold NonFactor
    decide +kernel
  · refine ⟨1, 1, 3, 13, by decide, by decide, by decide, by decide, rfl, Or.inl ?_⟩
    unfold NonFactor
    decide +kernel
  · refine ⟨1, 1, 3, 14, by decide, by decide, by decide, by decide, rfl, Or.inl ?_⟩
    unfold NonFactor
    decide +kernel
  · refine ⟨1, 1, 5, 13, by decide, by decide, by decide, by decide, rfl, Or.inl ?_⟩
    unfold NonFactor
    decide +kernel
  · refine ⟨1, 1, 7, 12, by decide, by decide, by decide, by decide, rfl, Or.inl ?_⟩
    unfold NonFactor
    decide +kernel
  · refine ⟨1, 1, 9, 11, by decide, by decide, by decide, by decide, rfl, Or.inl ?_⟩
    unfold NonFactor
    decide +kernel
  · refine ⟨1, 1, 5, 16, by decide, by decide, by decide, by decide, rfl, Or.inl ?_⟩
    unfold NonFactor
    decide +kernel

/- For each residue mod 4 the quotient is s+6. Both large budgets lie
strictly between adjacent root products and exceed twice the square of
the largest block size. -/
private theorem residue0 (s : ℕ) : HasBlocks (4*s+24) := by
  refine ⟨s+5, s+7, s+6, s+6, by omega, by omega, by omega, by omega, by omega, Or.inr ?_⟩
  have hm : max (max (s+5) (s+7)) (max (s+6) (s+6)) = s+7 := by omega
  rw [hm]
  refine ⟨by omega, by nlinarith, by nlinarith, ?_, ?_⟩
  · apply gap (s+6) (3*s+17) <;> nlinarith
  · apply gap (s+5) (3*s+18) <;> nlinarith

private theorem residue1 (s : ℕ) : HasBlocks (4*s+25) := by
  refine ⟨s+7, s+7, s+6, s+5, by omega, by omega, by omega, by omega, by omega, Or.inr ?_⟩
  have hm : max (max (s+7) (s+7)) (max (s+6) (s+5)) = s+7 := by omega
  rw [hm]
  refine ⟨by omega, by nlinarith, by nlinarith, ?_, ?_⟩
  · apply gap (s+6) (3*s+18) <;> nlinarith
  · apply gap (s+5) (3*s+19) <;> nlinarith

private theorem residue2 (s : ℕ) : HasBlocks (4*s+26) := by
  refine ⟨s+7, s+7, s+6, s+6, by omega, by omega, by omega, by omega, by omega, Or.inr ?_⟩
  have hm : max (max (s+7) (s+7)) (max (s+6) (s+6)) = s+7 := by omega
  rw [hm]
  refine ⟨by omega, by nlinarith, by nlinarith, ?_, ?_⟩
  · apply gap (s+6) (3*s+19) <;> nlinarith
  · apply gap (s+6) (3*s+19) <;> nlinarith

private theorem residue3 (s : ℕ) : HasBlocks (4*s+27) := by
  refine ⟨s+6, s+6, s+7, s+8, by omega, by omega, by omega, by omega, by omega, Or.inr ?_⟩
  have hm : max (max (s+6) (s+6)) (max (s+7) (s+8)) = s+8 := by omega
  rw [hm]
  refine ⟨by omega, by nlinarith, by nlinarith, ?_, ?_⟩
  · apply gap (s+6) (3*s+20) <;> nlinarith
  · apply gap (s+6) (3*s+20) <;> nlinarith

theorem templates {n : ℕ} (h : 10 ≤ n) :
    ∃ a b d e : ℕ, 0 < a ∧ 0 < b ∧ 0 < d ∧ 0 < e ∧ a+b+d+e = n ∧
    Blocked n (max (max a b) (max d e)) (a*b+b*d+d*e) (a*d+a*e+b*e) := by
  change HasBlocks n
  by_cases hn : n < 24
  · exact small h hn
  let s := (n - 24) / 4
  have cases : n = 4*s+24 ∨ n = 4*s+25 ∨ n = 4*s+26 ∨ n = 4*s+27 := by
    dsimp [s]
    omega
  rcases cases with he | he | he | he
  · rw [he]; exact residue0 s
  · rw [he]; exact residue1 s
  · rw [he]; exact residue2 s
  · rw [he]; exact residue3 s

end Boundary
