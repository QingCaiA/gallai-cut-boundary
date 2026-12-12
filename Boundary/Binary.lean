import Boundary.Plan

namespace Boundary
open Finset
variable {c : ℕ → ℕ → ℕ} {s a b : Finset ℕ} {i x : ℕ}

/-- A binary tree of nonempty vertex sets, with a single colour at each cut.
The two orientations are required explicitly. -/
inductive Binary (c : ℕ → ℕ → ℕ) : Finset ℕ → Prop
  | single (x : ℕ) : Binary c {x}
  | join {a b : Finset ℕ} (i : ℕ) (hd : Disjoint a b)
      (hc : ∀ x ∈ a, ∀ y ∈ b, c x y = i ∧ c y x = i)
      (left : Binary c a) (right : Binary c b) : Binary c (a ∪ b)

theorem Binary.nonempty (h : Binary c s) : s.Nonempty := by
  induction h with
  | single => exact singleton_nonempty _
  | join _ _ _ _ _ l _ => exact l.mono subset_union_left

private theorem singleton_union_eq_insert (u : ℕ) (t : Finset ℕ) : ({u} : Finset ℕ) ∪ t = insert u t := by
  ext z
  simp

private noncomputable def grow (x : ℕ) (a t : Finset ℕ) := if x ∈ t then t ∪ a else t

private theorem mg {t : Finset ℕ} {z : ℕ} :
    z ∈ grow x a t ↔ z ∈ t ∨ x ∈ t ∧ z ∈ a := by
  by_cases h : x ∈ t <;> simp [grow, h]

private theorem liftTree (hg : Good c s) (ha : a ⊆ s) (hx : x ∈ a) (hh : Hom c s a)
    (inside : Binary c a) (outer : Binary c b) (sub : b ⊆ insert x (s \ a)) :
    Binary c (grow x a b) := by
  induction outer with
  | single y =>
    by_cases h : x = y
    · subst y
      rw [grow, if_pos (mem_singleton_self _), singleton_union_eq_insert, insert_eq_of_mem hx]
      exact inside
    · simpa [grow, h] using (Binary.single (c := c) y)
  | @join l r j hd hc _ _ il ir =>
    have sl : l ⊆ insert x (s \ a) := subset_union_left.trans sub
    have sr : r ⊆ insert x (s \ a) := subset_union_right.trans sub
    have eq : grow x a (l ∪ r) = grow x a l ∪ grow x a r := by
      ext z
      simp only [mg, mem_union]
      tauto
    rw [eq]
    have sep {t : Finset ℕ} {y : ℕ} (ht : t ⊆ insert x (s \ a)) (hy : y ∈ t)
        (hn : x ∉ t) : y ∈ s ∧ y ∉ a :=
      mem_sdiff.mp ((mem_insert.mp (ht hy)).resolve_left (by rintro rfl; contradiction))
    have dx := disjoint_left.mp hd
    apply Binary.join j _ _ (il sl) (ir sr)
    · apply disjoint_left.mpr
      intro y hy hz
      rcases mg.mp hy with yl | ⟨xl, ya⟩ <;> rcases mg.mp hz with yr | ⟨xr, ya'⟩
      · exact dx yl yr
      · exact (sep sl yl (fun h => dx h xr)).2 ya'
      · exact (sep sr yr (dx xl)).2 ya
      · exact dx xl xr
    · intro u hu v hv
      rcases mg.mp hu with ul | ⟨xl, ua⟩ <;> rcases mg.mp hv with vr | ⟨xr, va⟩
      · exact hc u ul v vr
      · obtain ⟨us, un⟩ := sep sl ul (fun h => dx h xr)
        rw [hg.1 u us v (ha va), hh v va x hx u us un]
        exact ⟨(hc u ul x xr).2, (hc u ul x xr).2⟩
      · obtain ⟨vs, vn⟩ := sep sr vr (dx xl)
        rw [hg.1 v vs u (ha ua), hh u ua x hx v vs vn]
        exact ⟨(hc x xl v vr).1, (hc x xl v vr).1⟩
      · exact (dx xl xr).elim

theorem binary_of_zero {p : ℕ} (hp : Plan c s p) (hg : Good c s) (hz : p = 0) :
    Binary c s := by
  induction hp with
  | single => exact .single _
  | @pair t ht =>
    obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp ht
    rw [← singleton_union_eq_insert]
    apply Binary.join (c u v) (by simp [huv.symm]) _ (.single _) (.single _)
    simp only [mem_singleton, forall_eq, true_and]
    exact hg.1 v (by simp) u (by simp)
  | four => contradiction
  | @splice t d y p q hd hy hh _ _ io ii =>
    have sb : insert y (t \ d) ⊆ t := insert_subset (hd hy) sdiff_subset
    have ho := io (hg.restrict sb) (by omega)
    have hi := ii (hg.restrict hd) (by omega)
    have h := liftTree hg hd hy hh hi ho (Subset.refl _)
    have eq : grow y d (insert y (t \ d)) = t := by
      ext z
      simp only [mg, mem_insert, mem_sdiff, or_iff_not_imp_left]
      by_cases h : z = y
      · subst z
        simp [hd hy]
      by_cases e : z ∈ d <;> simp [h, e, show z ∈ d → z ∈ t from fun hz => hd hz]

    exact eq ▸ h

end Boundary
