import Boundary.Model
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Binary realisations of arbitrary two-colour cross-block totals for at
least five positive blocks of total order at most eight. -/
namespace Boundary
open Finset

private def peels (x y z u v a b : ℕ) : Prop :=
  let p := x*(y+(z+(u+v)))
  let q := y*(z+(u+v))
  let j := z*(u+v)
  let k := u*v
  ∃ i₁ ∈ range 2, ∃ i₂ ∈ range 2, ∃ i₃ ∈ range 2, ∃ i₄ ∈ range 2,
    a = i₁*p + i₂*q + i₃*j + i₄*k ∧
    b = (1-i₁)*p + (1-i₂)*q + (1-i₃)*j + (1-i₄)*k

private noncomputable instance (x y z u v a b : ℕ) : Decidable (peels x y z u v a b) := by
  unfold peels
  infer_instance

private def options (x y z u v a b : ℕ) : Prop :=
  peels x y z u v a b ∨ peels y x u z v a b ∨ peels y u z x v a b

private noncomputable instance (x y z u v a b : ℕ) : Decidable (options x y z u v a b) := by
  unfold options
  infer_instance

private def full (x y z u v L : ℕ) : Prop :=
  ∀ a ∈ range (L+1), options x y z u v a (L-a)

private noncomputable instance (x y z u v L : ℕ) : Decidable (full x y z u v L) := by
  unfold full
  infer_instance

/-- The seven possible decreasing weight lists. A choice of three orders
of peeling suffices for all the possible cross-block counts. -/
private theorem table {x y z u v a b : ℕ} (hv : 0 < v)
    (h₁ : y ≤ x) (h₂ : z ≤ y) (h₃ : u ≤ z) (h₄ : v ≤ u)
    (hn : x+(y+(z+(u+v))) ≤ 8)
    (he : (x+(y+(z+(u+v))))^2 = x^2+(y^2+(z^2+(u^2+v^2))) + 2*(a+b)) :
    options x y z u v a b := by
  have cert : full 1 1 1 1 1 10 ∧ full 2 1 1 1 1 14 ∧ full 2 2 1 1 1 19 ∧
      full 3 1 1 1 1 18 ∧ full 2 2 2 1 1 25 ∧ full 3 2 1 1 1 24 ∧ full 4 1 1 1 1 22 := by
    decide +kernel
  have check : full x y z u v (a+b) := by
    obtain ⟨rfl, rfl⟩ : u = 1 ∧ v = 1 := by omega
    have h : x = 1 ∧ y = 1 ∧ z = 1 ∨ x = 2 ∧ y = 1 ∧ z = 1 ∨
        x = 2 ∧ y = 2 ∧ z = 1 ∨ x = 3 ∧ y = 1 ∧ z = 1 ∨
        x = 2 ∧ y = 2 ∧ z = 2 ∨ x = 3 ∧ y = 2 ∧ z = 1 ∨ x = 4 ∧ y = 1 ∧ z = 1 := by
      omega
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [show a + b = 10 by omega]; exact cert.1
    · rw [show a + b = 14 by omega]; exact cert.2.1
    · rw [show a + b = 19 by omega]; exact cert.2.2.1
    · rw [show a + b = 18 by omega]; exact cert.2.2.2.1
    · rw [show a + b = 25 by omega]; exact cert.2.2.2.2.1
    · rw [show a + b = 24 by omega]; exact cert.2.2.2.2.2.1
    · rw [show a + b = 22 by omega]; exact cert.2.2.2.2.2.2
  simpa using check a (mem_range.mpr (by omega))

private theorem price {j : ℕ} (h : j ∈ range 2) (r t i w : ℕ) :
    (if (if j = 1 then r else t) = i then 2*w else 0) =
      (if r = i then 2*(j*w) else 0) + (if t = i then 2*((1-j)*w) else 0) := by
  have h' := mem_range.mp h
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl <;> simp

private theorem assemble {x y z u v a b r t : ℕ} {X Y Z U V : ℕ → ℕ}
    (mx : Model x X) (my : Model y Y) (mz : Model z Z) (mu : Model u U) (mv : Model v V)
    (h : peels x y z u v a b) :
    Model (x+(y+(z+(u+v)))) (fun i => X i+(Y i+(Z i+(U i+V i))) +
      (if r = i then 2*a else 0) + (if t = i then 2*b else 0)) := by
  obtain ⟨j,hj,k,hk,l,hl,m,hm,rfl,rfl⟩ := h
  let col := fun i : ℕ => if i = 1 then r else t
  convert Model.node (col j) mx (Model.node (col k) my
      (Model.node (col l) mz (Model.node (col m) mu mv))) using 1
  funext i
  dsimp [col]
  rw [price hj, price hk, price hl, price hm]
  split_ifs <;> ring

private theorem sortedFive {x y z u v a b r t : ℕ} {X Y Z U V : ℕ → ℕ}
    (mx : Model x X) (my : Model y Y) (mz : Model z Z) (mu : Model u U) (mv : Model v V)
    (h : options x y z u v a b) :
    Model (x+(y+(z+(u+v)))) (fun i => X i+(Y i+(Z i+(U i+V i))) +
      (if r = i then 2*a else 0) + (if t = i then 2*b else 0)) := by
  rcases h with h | h | h
  · exact assemble mx my mz mu mv h
  · convert assemble (r := r) (t := t) my mx mu mz mv h using 1
    · ac_rfl
    · funext i; ac_rfl
  · convert assemble (r := r) (t := t) my mu mz mx mv h using 1
    · ac_rfl
    · funext i; ac_rfl

variable {s : Finset ℕ} {w : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {r t a b : ℕ}

private theorem takeLargest (w : ℕ → ℕ) {k : ℕ} (hk : s.card = k+1) :
    ∃ x u, s = insert x u ∧ x ∉ u ∧ u.card = k ∧ ∀ y ∈ u, w y ≤ w x := by
  obtain ⟨x, hx, hm⟩ := exists_max_image s w (card_pos.mp (by omega))
  exact ⟨x, s.erase x, (insert_erase hx).symm, by simp,
    by rw [card_erase_of_mem hx, hk, Nat.add_sub_cancel],
    fun y hy => hm y (mem_of_mem_erase hy)⟩

private theorem five (hk : s.card = 5) (hw : ∀ x ∈ s, 0 < w x)
    (hf : ∀ x ∈ s, Model (w x) (f x)) (hn : (∑ x ∈ s, w x) ≤ 8)
    (he : (∑ x ∈ s, w x)^2 = (∑ x ∈ s, (w x)^2) + 2*(a+b)) :
    Model (∑ x ∈ s, w x) (fun i => (∑ x ∈ s, f x i) +
      (if r = i then 2*a else 0) + (if t = i then 2*b else 0)) := by
  obtain ⟨x, s₁, rfl, hx, hk₁, max₁⟩ := takeLargest (k := 4) w hk
  obtain ⟨y, s₂, rfl, hy, hk₂, max₂⟩ := takeLargest (k := 3) w hk₁
  obtain ⟨z, s₃, rfl, hz, hk₃, max₃⟩ := takeLargest (k := 2) w hk₂
  obtain ⟨u, s₄, rfl, hu, hk₄, max₄⟩ := takeLargest (k := 1) w hk₃
  obtain ⟨v, rfl⟩ := card_eq_one.mp hk₄
  simp only [sum_insert hx, sum_insert hy, sum_insert hz, sum_insert hu,
    sum_singleton] at hn he ⊢
  have ho := table (hw v (by simp)) (max₁ y (by simp)) (max₂ z (by simp))
    (max₃ u (by simp)) (max₄ v (by simp)) hn he
  exact sortedFive (hf x (by simp)) (hf y (by simp)) (hf z (by simp))
    (hf u (by simp)) (hf v (by simp)) ho

private theorem singletonBlock (hk : 6 ≤ s.card) (hw : ∀ x ∈ s, 0 < w x)
    (hn : (∑ x ∈ s, w x) ≤ 8) : ∃ x ∈ s, w x = 1 := by
  by_contra! h
  have hsum : (∑ _x ∈ s, 2) ≤ ∑ x ∈ s, w x := by
    exact sum_le_sum fun x hx => by have := hw x hx; have := h x hx; omega
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at hsum
  omega

/-- Each block sees at least five vertices outside it. Hence one budget
has enough edges to attach a singleton to the remaining vertices. -/
private theorem enough (hk : 6 ≤ s.card) (hw : ∀ x ∈ s, 0 < w x)
    (he : (∑ x ∈ s, w x)^2 = (∑ x ∈ s, (w x)^2) + 2*(a+b)) :
    (∑ x ∈ s, w x) ≤ a + 1 ∨ (∑ x ∈ s, w x) ≤ b + 1 := by
  let n := ∑ x ∈ s, w x
  have hsum : (∑ x ∈ s, ((w x)^2 + 5*w x)) ≤ ∑ x ∈ s, n*w x := by
    apply sum_le_sum
    intro x hx
    have hy : (∑ _y ∈ s.erase x, 1) ≤ ∑ y ∈ s.erase x, w y := by
      exact sum_le_sum fun y h => hw y (mem_of_mem_erase h)
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, card_erase_of_mem hx] at hy
    have hle : w x + 5 ≤ n := by
      unfold n
      rw [← add_sum_erase s w hx]
      omega
    nlinarith [Nat.mul_le_mul_right (w x) hle]
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  unfold n at hsum
  rw [← sq, he] at hsum
  omega

theorem many (hk : 5 ≤ s.card) (hw : ∀ x ∈ s, 0 < w x)
    (hf : ∀ x ∈ s, Model (w x) (f x)) (hn : (∑ x ∈ s, w x) ≤ 8)
    (he : (∑ x ∈ s, w x)^2 = (∑ x ∈ s, (w x)^2) + 2*(a+b)) :
    Model (∑ x ∈ s, w x) (fun i => (∑ x ∈ s, f x i) +
      (if r = i then 2*a else 0) + (if t = i then 2*b else 0)) := by
  induction s using Finset.strongInductionOn generalizing a b with
  | _ s ih =>
    by_cases hk' : s.card = 5
    · exact five hk' hw hf hn he
    obtain ⟨x,hx,hxw⟩ := singletonBlock (by omega) hw hn
    have hb := enough (by omega) hw he
    have hy : 5 ≤ (s.erase x).card := by rw [card_erase_of_mem hx]; omega
    have hm : Model 1 (f x) := hxw ▸ hf x hx
    have sum (g : ℕ → ℕ) : (∑ y ∈ s, g y) = g x + ∑ y ∈ s.erase x, g y :=
      (add_sum_erase s g hx).symm
    simp only [sum, hxw] at he hb hn ⊢
    let n := ∑ y ∈ s.erase x, w y
    have smaller (p q : ℕ) (hpq : a+b = n + (p+q)) :=
      ih (s.erase x) (erase_ssubset hx) (a := p) (b := q) hy (fun y h => hw y (mem_of_mem_erase h))
        (fun y h => hf y (mem_of_mem_erase h)) (by omega) (by
          rw [hpq] at he
          unfold n at he
          nlinarith)
    rcases hb with ha | hb
    · have eq : a = n + (a-n) := by unfold n; omega
      convert Model.node r hm (smaller (a-n) b (by omega)) using 1
      funext i
      rw [one_mul]
      change _ = _ + _ + (if r = i then 2*n else 0)
      split_ifs <;> omega
    · have eq : b = n + (b-n) := by unfold n; omega
      convert Model.node t hm (smaller a (b-n) (by omega)) using 1
      funext i
      rw [one_mul]
      change _ = _ + _ + (if t = i then 2*n else 0)
      split_ifs <;> omega

end Boundary
