import Boundary.Gallai
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A bound on the palette of a Gallai colouring with no nontrivial proper
homogeneous vertex set.  The proof uses only the incident colours at a vertex. -/

namespace Boundary
open Finset

variable {c : ℕ → ℕ → ℕ} {s : Finset ℕ} {v i j : ℕ}

-- Two colours seen only once at v, on vx and vy, would each be forced
-- onto xy.  To force one direction, let z be a neighbour where x sees
-- the colour of vy.  The triangle vxz forces z to be y.
private theorem forced (hg : Good c s) (hp : PrimeBlock c s)
    (hv : v ∈ s) (hj : j ∈ palette c s)
    {x y : ℕ} (hx : x ∈ s) (hx' : c v x = i) (hij : i ≠ j)
    (fi : ∀ z ∈ s.erase v, c v z = i → z = x)
    (fj : ∀ z ∈ s.erase v, c v z = j → z = y) : c x y = j := by
  obtain ⟨z, hz, hxz⟩ := prime_sees hg hp hx hj
  obtain ⟨hzx, hz'⟩ := mem_erase.mp hz
  have hzv : z ≠ v := by
    intro he
    subst z
    exact hij (hx'.symm.trans ((hg.1 v hv x hx).trans hxz))
  have hz'' := mem_erase.mpr ⟨hzv, hz'⟩
  rcases hg.2 v hv x hx z hz' with h | h | h
  · exact (hzx (fi z hz'' (h.symm.trans hx'))).elim
  · exact (hij (hx'.symm.trans (h.trans hxz))).elim
  · rw [← fj z hz'' (h.trans hxz), hxz]

private theorem atMostOne (hg : Good c s) (hp : PrimeBlock c s)
    (hv : v ∈ s) (hi : i ∈ palette c s) (hj : j ∈ palette c s)
    (si : ((s.erase v).filter fun z => c v z = i).card = 1)
    (sj : ((s.erase v).filter fun z => c v z = j).card = 1) : i = j := by
  obtain ⟨x, hx⟩ := card_eq_one.mp si
  obtain ⟨y, hy⟩ := card_eq_one.mp sj
  obtain ⟨hxv, hx'⟩ := mem_filter.mp (hx.symm ▸ mem_singleton_self x :
    x ∈ (s.erase v).filter (fun z => c v z = i))
  obtain ⟨hyv, hy'⟩ := mem_filter.mp (hy.symm ▸ mem_singleton_self y :
    y ∈ (s.erase v).filter (fun z => c v z = j))
  have fi : ∀ z ∈ s.erase v, c v z = i → z = x := by
    intro z hz h
    exact mem_singleton.mp (hx ▸ mem_filter.mpr ⟨hz, h⟩ : z ∈ ({x} : Finset ℕ))
  have fj : ∀ z ∈ s.erase v, c v z = j → z = y := by
    intro z hz h
    exact mem_singleton.mp (hy ▸ mem_filter.mpr ⟨hz, h⟩ : z ∈ ({y} : Finset ℕ))
  have xs := (mem_erase.mp hxv).2
  have ys := (mem_erase.mp hyv).2
  by_contra h
  have xy := forced hg hp hv hj xs hx' h fi fj
  have yx := forced hg hp hv hi ys hy' (Ne.symm h) fj fi
  exact h (yx.symm.trans ((hg.1 y ys x xs).trans xy))

theorem prime_density (hg : Good c s) (hp : PrimeBlock c s) (hs : s.Nonempty) :
    2 * (palette c s).card ≤ s.card := by
  obtain ⟨v, hv⟩ := hs
  let d := fun i => ((s.erase v).filter fun z => c v z = i).card
  have lone : ((palette c s).filter fun i => d i = 1).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi, si⟩ := mem_filter.mp hi
    obtain ⟨hj, sj⟩ := mem_filter.mp hj
    exact atMostOne hg hp hv hi hj si sj
  have sd : ∑ i ∈ palette c s, d i = (s.erase v).card := by
    apply Eq.symm
    apply card_eq_sum_card_fiberwise (f := c v)
    intro x hx
    obtain ⟨hn, hsx⟩ := mem_erase.mp hx
    exact mem_palette.mpr ⟨v, hv, x, hsx, hn.symm, rfl⟩
  have estimate : ∑ _i ∈ palette c s, 2 ≤
      ∑ i ∈ palette c s, (d i + if d i = 1 then 1 else 0) := by
    refine sum_le_sum ?_
    intro i hi
    obtain ⟨z, hz, he⟩ := prime_sees hg hp hv hi
    have pos : 0 < d i := card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, he⟩⟩
    split <;> omega
  rw [sum_add_distrib, sd, sum_const, ← sum_filter,
    sum_const, card_erase_of_mem hv] at estimate
  change (palette c s).card * 2 ≤ s.card - 1 +
    ((palette c s).filter fun i => d i = 1).card * 1 at estimate
  omega

theorem noSmallPalette (hp : PrimeBlock c s) (hs : 3 ≤ s.card) :
    2 ≤ (palette c s).card := by
  by_contra! h
  have small := card_le_one.mp (show (palette c s).card ≤ 1 by omega)
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < s.card by omega)
  let A : Finset ℕ := {x, y}
  have hA : A ⊆ s := by
    intro a ha
    simp only [A, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hx
    · exact hy
  have hcard : A.card = 2 := by simp [A, hxy]
  have ha : Hom c s A := by
    intro a h₁ b h₂ z hz hn
    have az : a ≠ z := by rintro rfl; contradiction
    have bz : b ≠ z := by rintro rfl; contradiction
    exact small (c a z) (mem_palette.mpr ⟨a, hA h₁, z, hz, az, rfl⟩)
      (c b z) (mem_palette.mpr ⟨b, hA h₂, z, hz, bz, rfl⟩)
  have := hp A hA hcard.ge ha
  rw [this] at hcard
  omega

theorem primitive (hg : Good c s) (hp : PrimeBlock c s) (hs : 3 ≤ s.card)
    (hr : s.card ≤ (palette c s).card + 2) :
    s.card = 4 ∧ (palette c s).card = 2 := by
  have := prime_density hg hp (card_pos.mp (by omega))
  have := noSmallPalette hp hs
  omega

-- Suppose v sees x,z in colour i and y in j. The pair x,z cannot form
-- a proper homogeneous set, so y must distinguish them.
private theorem p4At (hg : Good c s) (hp : PrimeBlock c s) (h4 : s.card = 4)
    {x y z : ℕ} (hv : v ∈ s) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (hxv : x ≠ v) (hyv : y ≠ v) (hxy : x ≠ y)
    (hzv : z ≠ v) (hzx : z ≠ x) (hzy : z ≠ y)
    (hij : i ≠ j) (hpal : palette c s = {i,j})
    (vx : c v x = i) (vy : c v y = j) (vz : c v z = i) :
    ∃ a b d e r t, s = {a,b,d,e} ∧ r ≠ t ∧ c a b = r ∧ c b d = r ∧ c d e = r ∧
      c a d = t ∧ c a e = t ∧ c b e = t := by
  have hall : s = {v,x,y,z} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, hv, hx, hy, hz]
    · simp [h4, hxv.symm, hyv.symm, hxy, hzv.symm, hzx.symm, hzy.symm]
  have two : ∀ u ∈ s, ∀ w ∈ s, u ≠ w → c u w = i ∨ c u w = j := by
    intro u hu w hw hn
    have hm : c u w ∈ palette c s := mem_palette.mpr ⟨u, hu, w, hw, hn, rfl⟩
    rwa [hpal, mem_insert, mem_singleton] at hm
  have diff : c x y ≠ c z y := by
    intro he
    have hh : Hom c s {x,z} := by
      intro a ha b hb w hw nw
      have same : c x w = c z w := by
        rw [hall] at hw
        simp only [mem_insert, mem_singleton] at hw nw
        rcases hw with h | h | h | h
        · rw [h, hg.1 x hx _ hv, hg.1 z hz _ hv, vx, vz]
        · exact (nw (Or.inl h)).elim
        · exact h.symm ▸ he
        · exact (nw (Or.inr h)).elim
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;>
        first | exact same | exact same.symm
    have heq := hp {x,z} (by simp [insert_subset_iff, hx, hz])
      (card_pair hzx.symm).ge hh
    have hc := congrArg Finset.card heq
    rw [h4, card_pair hzx.symm] at hc
    contradiction
  have xz : c x z = j := by
    rcases two x hx z hz hzx.symm with hi | hj
    · -- If xz had colour i, either x or z would see no j.
      have forceY : ∀ a ∈ s, ∀ b ∈ s, s = {v,a,y,b} → c v a = i →
          c a b = i → c a y = j := by
        intro a ha b _ ha' va ab
        obtain ⟨w, hw, he⟩ := prime_sees hg hp ha
          (show j ∈ palette c s from mem_palette.mpr ⟨v, hv, y, hy, hyv.symm, vy⟩)
        rw [ha'] at hw
        simp only [mem_erase, mem_insert, mem_singleton] at hw
        rcases hw with ⟨hwa, hw | hw | hw | hw⟩
        · subst w
          exact (hij (va.symm.trans ((hg.1 v hv a ha).trans he))).elim
        · exact (hwa hw).elim
        · exact hw ▸ he
        · subst w
          exact (hij (ab.symm.trans he)).elim
      have xy := forceY x hx z hz hall vx hi
      have zy := forceY z hz x hx (by rw [hall]; ext; simp [or_comm, or_left_comm, or_assoc])
        vz ((hg.1 z hz x hx).trans hi)
      exact (diff (xy.trans zy.symm)).elim
    · exact hj
  rcases two x hx y hy hxy with xy | xy
  · have zy := (two z hz y hy hzy).resolve_left (fun h => diff (xy.trans h.symm))
    refine ⟨z, v, x, y, i, j, ?_, hij, (hg.1 z hz v hv).trans vz, vx, xy,
      (hg.1 z hz x hx).trans xz, zy, vy⟩
    rw [hall]
    ext
    simp [or_comm, or_left_comm, or_assoc]
  · have zy := (two z hz y hy hzy).resolve_right (fun h => diff (xy.trans h.symm))
    refine ⟨x, v, z, y, i, j, ?_, hij, (hg.1 x hx v hv).trans vx, vz, zy, xz, xy, vy⟩
    rw [hall]
    ext
    simp [or_comm, or_left_comm, or_assoc]

theorem primitive_p4 (hg : Good c s) (hp : PrimeBlock c s) (hs : 3 ≤ s.card)
    (hr : s.card ≤ (palette c s).card + 2) :
    ∃ a b d e r t, s = {a,b,d,e} ∧ r ≠ t ∧ c a b = r ∧ c b d = r ∧ c d e = r ∧
      c a d = t ∧ c a e = t ∧ c b e = t := by
  obtain ⟨h4, h2⟩ := primitive hg hp hs hr
  obtain ⟨i, j, hij, hpal⟩ := card_eq_two.mp h2
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < s.card by omega)
  have seen : ∀ k ∈ ({i,j} : Finset ℕ), ∃ w ∈ s.erase v, c v w = k := by
    intro k hk
    exact prime_sees hg hp hv (hpal.symm ▸ hk)
  obtain ⟨x, hx, vx⟩ := seen i (by simp)
  obtain ⟨y, hy, vy⟩ := seen j (by simp)
  obtain ⟨hxv, hx⟩ := mem_erase.mp hx
  obtain ⟨hyv, hy⟩ := mem_erase.mp hy
  have hxy : x ≠ y := by rintro rfl; exact hij (vx.symm.trans vy)
  obtain ⟨z, hz, hn⟩ := exists_mem_not_mem_of_card_lt_card
    (show ({v,x,y} : Finset ℕ).card < s.card from
      lt_of_le_of_lt card_le_three (by omega))
  simp only [mem_insert, mem_singleton, not_or] at hn
  obtain ⟨hzv, hzx, hzy⟩ := hn
  have vz : c v z ∈ palette c s := mem_palette.mpr ⟨v, hv, z, hz, Ne.symm hzv, rfl⟩
  rw [hpal, mem_insert, mem_singleton] at vz
  rcases vz with vz | vz
  · exact p4At hg hp h4 hv hx hy hz hxv hyv hxy hzv hzx hzy hij hpal vx vy vz
  · exact p4At hg hp h4 hv hy hx hz hyv hxv hxy.symm hzv hzy hzx hij.symm
      (by rw [hpal]; ext; simp [or_comm]) vy vx vz

end Boundary
