import Boundary.Counting
import Boundary.Model

/-! A numerical cut expression can be realized on any set of the right
cardinality. Reading the cuts of a binary colouring gives such an expression. -/
namespace Boundary
open Finset

variable {c f : ℕ → ℕ → ℕ} {s : Finset ℕ}

theorem Binary.good (h : Binary c s) : Good c s := by
  induction h with
  | single x => simp [Good]
  | @join a b i _ hc _ _ il ir =>
    constructor
    · intro x hx y hy
      rcases mem_union.mp hx with ha | ha <;> rcases mem_union.mp hy with hb | hb
      · exact il.1 x ha y hb
      · exact (hc x ha y hb).1.trans (hc x ha y hb).2.symm
      · exact (hc y hb x ha).2.trans (hc y hb x ha).1.symm
      · exact ir.1 x ha y hb
    · intro x hx y hy z hz
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy <;>
        rcases mem_union.mp hz with hz | hz
      · exact il.2 x hx y hy z hz
      · exact Or.inr (Or.inr ((hc x hx z hz).1.trans (hc y hy z hz).1.symm))
      · exact Or.inr (Or.inl ((hc x hx y hy).1.trans (hc z hz y hy).2.symm))
      · exact Or.inl ((hc x hx y hy).1.trans (hc x hx z hz).1.symm)
      · exact Or.inl ((hc y hy x hx).2.trans (hc z hz x hx).2.symm)
      · exact Or.inr (Or.inl ((hc y hy x hx).2.trans (hc y hy z hz).1.symm))
      · exact Or.inr (Or.inr ((hc z hz x hx).2.trans (hc z hz y hy).2.symm))
      · exact ir.2 x hx y hy z hz

theorem to_model (h : Binary c s) : Model s.card (mass c s) := by
  induction h with
  | single x =>
    have eq : mass c {x} = fun _ => 0 := by funext j; simp [mass]
    rw [eq, card_singleton]
    exact .leaf
  | @join a b i hd hc _ _ il ir =>
    rw [card_union_of_disjoint hd, funext (mass_union hd hc)]
    exact .node i il ir

private theorem copyTree (h : Binary c s)
    (hf : ∀ x ∈ s, ∀ y ∈ s, f x y = c x y) : Binary f s := by
  induction h with
  | single x => exact .single x
  | @join a b i hd hc _ _ il ir =>
    have hl : a ⊆ a ∪ b := subset_union_left
    have hr : b ⊆ a ∪ b := subset_union_right
    refine .join i hd ?_ (il (fun x hx y hy => hf x (hl hx) y (hl hy)))
      (ir (fun x hx y hy => hf x (hr hx) y (hr hy)))
    intro x hx y hy
    rw [hf x (hl hx) y (hr hy), hf y (hr hy) x (hl hx)]
    exact hc x hx y hy

private theorem copyMass (hf : ∀ x ∈ s, ∀ y ∈ s, f x y = c x y) :
    mass f s = mass c s := by
  funext j
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  rw [hf x hx y hy]

/-- Realize every numerical cut tree, including its colour labels, on s. -/
theorem realize {n : ℕ} {w : ℕ → ℕ} (h : Model n w) {s : Finset ℕ} (hs : s.card = n) :
    ∃ c : ℕ → ℕ → ℕ, Good c s ∧ Binary c s ∧ mass c s = w := by
  induction h generalizing s with
  | leaf =>
    obtain ⟨x,rfl⟩ := card_eq_one.mp hs
    have ht : Binary (fun _ _ => 0) {x} := .single x
    exact ⟨_, ht.good, ht, by funext j; simp [mass]⟩
  | @node x y u v i _ _ il ir =>
    obtain ⟨a,ha,ax⟩ := exists_subset_card_eq (show x ≤ s.card by omega)
    let b := s \ a
    have hd : Disjoint a b := disjoint_sdiff
    have eq : a ∪ b = s := union_sdiff_of_subset ha
    have by' : b.card = y := by
      have h := card_union_of_disjoint hd
      rw [eq] at h
      omega
    obtain ⟨l,_,tl,ml⟩ := il ax
    obtain ⟨r,_,tr,mr⟩ := ir by'
    let g := fun j k => if j ∈ a then (if k ∈ a then l j k else i)
      else (if k ∈ a then i else r j k)
    have gl : ∀ j ∈ a, ∀ k ∈ a, g j k = l j k := by
      intro j hj k hk
      simp [g, hj, hk]
    have gr : ∀ j ∈ b, ∀ k ∈ b, g j k = r j k := by
      intro j hj k hk
      simp [g, disjoint_left.mp hd.symm hj, disjoint_left.mp hd.symm hk]
    have hc : ∀ j ∈ a, ∀ k ∈ b, g j k = i ∧ g k j = i := by
      intro j hj k hk
      simp [g, hj, disjoint_left.mp hd.symm hk]
    rw [← eq]
    have ht : Binary g (a ∪ b) := .join i hd hc (copyTree tl gl) (copyTree tr gr)
    refine ⟨g, ht.good, ht, ?_⟩
    funext j
    rw [mass_union hd hc, copyMass gl, copyMass gr, ax, by', ml, mr]

end Boundary
