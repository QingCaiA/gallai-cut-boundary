import Boundary.Model
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Weighted counting in a two-colour quotient. For each unordered pair,
count the product of the vertex weights in the increasing orientation. -/
namespace Boundary
open Finset

private theorem twoLabels (p : Finset ℕ) (hp : p.card ≤ 2) :
    ∃ r t : ℕ, ∀ i ∈ p, i = r ∨ i = t := by
  rcases show p.card = 0 ∨ p.card = 1 ∨ p.card = 2 by omega with h | h | h
  · rw [card_eq_zero.mp h]
    exact ⟨0, 1, by simp⟩
  · obtain ⟨r, rfl⟩ := card_eq_one.mp h
    exact ⟨r, r, by simp⟩
  · obtain ⟨r,t,_,rfl⟩ := card_eq_two.mp h
    exact ⟨r, t, by simp⟩

private theorem bothWays (s : Finset ℕ) (F : ℕ → ℕ → ℕ) :
    (∑ x ∈ s, ∑ y ∈ s, (F x y + F y x)) = 2 * (∑ x ∈ s, ∑ y ∈ s, F x y) := by
  simp only [sum_add_distrib]
  rw [two_mul]
  congr 1
  exact sum_comm

theorem totals {s : Finset ℕ} {c : ℕ → ℕ → ℕ} (hg : Good c s)
    (hp : (palette c s).card ≤ 2) (w : ℕ → ℕ) (f : ℕ → ℕ → ℕ) :
    ∃ r t a b : ℕ, (∑ x ∈ s, w x)^2 = (∑ x ∈ s, (w x)^2) + 2*(a+b) ∧
      load c s w f = (fun i => (∑ x ∈ s, f x i) + (if r = i then 2*a else 0) +
        (if t = i then 2*b else 0)) := by
  obtain ⟨r,t,cover⟩ := twoLabels _ hp
  let R := fun x y => if x < y ∧ c x y = r then w x * w y else 0
  let B := fun x y => if x < y ∧ c x y ≠ r then w x * w y else 0
  let a := ∑ x ∈ s, ∑ y ∈ s, R x y
  let b := ∑ x ∈ s, ∑ y ∈ s, B x y
  have hr : (∑ x ∈ s, ∑ y ∈ s, (R x y + R y x)) = 2*a := bothWays s R
  have hb : (∑ x ∈ s, ∑ y ∈ s, (B x y + B y x)) = 2*b := bothWays s B
  refine ⟨r,t,a,b,?_,?_⟩
  · have diag (x : ℕ) (hx : x ∈ s) :
        (∑ y ∈ s, if x = y then (w x)^2 else 0) = (w x)^2 := by
      rw [sum_eq_single_of_mem x hx (by intro y _ hy; simp [Ne.symm hy]), if_pos rfl]
    have all (x y : ℕ) : w x * w y = (if x = y then (w x)^2 else 0) +
        (R x y + R y x) + (B x y + B y x) := by
      rcases lt_trichotomy x y with h | h | h
      · by_cases v : c x y = r <;> simp [R, B, h, v, h.ne, not_lt.mpr h.le]
      · subst y
        simp [R, B, pow_two]
      · by_cases v : c y x = r <;> simp [R, B, h, v, h.ne', not_lt.mpr h.le, Nat.mul_comm]
    have hd : (∑ x ∈ s, ∑ y ∈ s, if x = y then (w x)^2 else 0) =
        ∑ x ∈ s, (w x)^2 := sum_congr rfl diag
    rw [pow_two, sum_mul]
    simp_rw [mul_sum, all]
    simp only [sum_add_distrib] at hr hb ⊢
    rw [hd, hr, hb]
    ring
  · funext i
    have splitEdge (x : ℕ) (hx : x ∈ s) (y : ℕ) (hy : y ∈ s) :
        (if x ≠ y ∧ c x y = i then w x * w y else 0) =
          (if r = i then R x y + R y x else 0) +
          (if t = i then B x y + B y x else 0) := by
      by_cases h : x = y
      · subst y
        simp [R, B]
      have hh : c x y = r ∨ c x y = t := cover _ (mem_palette.mpr ⟨x,hx,y,hy,h,rfl⟩)
      have symm := hg.1 y hy x hx
      rcases lt_or_gt_of_ne h with lt | gt
      · by_cases e : c x y = r
        · simp [R, B, h, e, lt, not_lt.mpr lt.le]
        · have et := hh.resolve_left e
          simp [R, B, h, et, show t ≠ r by omega, lt, not_lt.mpr lt.le]
      · by_cases e : c x y = r
        · simp [R, B, h, symm, e, gt, not_lt.mpr gt.le, Nat.mul_comm]
        · have et := hh.resolve_left e
          simp [R, B, h, symm, et, show t ≠ r by omega, gt, not_lt.mpr gt.le, Nat.mul_comm]
    unfold load
    rw [add_assoc]
    congr 1
    calc
      _ = ∑ x ∈ s, ∑ y ∈ s, ((if r = i then R x y + R y x else 0) +
          (if t = i then B x y + B y x else 0)) :=
        sum_congr rfl (fun x hx => sum_congr rfl (splitEdge x hx))
      _ = _ := by
        by_cases hr' : r = i <;> by_cases hb' : t = i <;>
          simp only [hr', hb', if_true, if_false, add_zero, zero_add, sum_const_zero,
            sum_add_distrib] at hr hb ⊢ <;> omega

end Boundary
