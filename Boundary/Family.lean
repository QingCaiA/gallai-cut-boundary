import Boundary.Basic

/-! The two colours between parts follow a four-vertex path and its complement.
Inside a part the larger endpoint determines the colour. -/
namespace Boundary
open Finset

private noncomputable def part (a b d x : ℕ) : ℕ :=
  if x < a then 0 else if x < a+b then 1 else if x < a+b+d then 2 else 3

private noncomputable def betweenParts (p q : ℕ) : ℕ :=
  if p + 1 = q ∨ q + 1 = p then 0 else 1

private noncomputable def four (a b d x y : ℕ) : ℕ :=
  if part a b d x = part a b d y then max x y + 2
  else betweenParts (part a b d x) (part a b d y)

private theorem fourGood (a b d : ℕ) (s : Finset ℕ) : Good (four a b d) s := by
  constructor
  · intro x _ y _
    simp only [four, betweenParts, max_comm x y,
      eq_comm (a := part a b d x) (b := part a b d y), or_comm]
  · intro x _ y _ z _
    by_cases hxy : part a b d x = part a b d y
    · by_cases hyz : part a b d y = part a b d z
      · simp only [four, hxy, hyz, if_true]
        omega
      · right
        right
        simp [four, hxy, hyz]
    · by_cases hxz : part a b d x = part a b d z
      · right
        left
        simp only [four, ← hxz, hxy, Ne.symm hxy, if_false, betweenParts, or_comm]
      · by_cases hyz : part a b d y = part a b d z
        · left
          simp [four, ← hyz, hxy]
        · simp only [four, hxy, hxz, hyz, if_false, betweenParts]
          split_ifs <;> simp

/-- Collect a sum by the four consecutive intervals. -/
private theorem sumParts (a b d e : ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ range (a+b+d+e), f (part a b d x)) =
      a * f 0 + b * f 1 + d * f 2 + e * f 3 := by
  have hc {n v : ℕ} {g : ℕ → ℕ} (hg : ∀ x < n, g x = v) :
      (∑ x ∈ range n, g x) = n * v := by
    rw [sum_const_nat (m := v) (fun x hx => hg x (mem_range.mp hx)), card_range]
  rw [sum_range_add, sum_range_add, sum_range_add]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·) <;> apply hc <;> intro x hx <;> unfold part <;>
        split_ifs <;> first | rfl | omega
    · apply hc
      intro x hx
      unfold part
      split_ifs <;> first | rfl | omega
  · apply hc
    intro x hx
    unfold part
    split_ifs <;> first | rfl | omega

private noncomputable def hit (i p q : ℕ) : ℕ :=
  if p ≠ q ∧ betweenParts p q = i then 1 else 0

private theorem crossHit {i : ℕ} (hi : i < 2) (a b d x y : ℕ) :
    (if x ≠ y ∧ four a b d x y = i then 1 else 0) =
      hit i (part a b d x) (part a b d y) := by
  by_cases h : part a b d x = part a b d y
  · have hne : max x y + 2 ≠ i := by omega
    simp [four, h, hne, hit]
  · have hne : x ≠ y := fun he => h (congrArg (part a b d) he)
    simp [four, h, hne, hit]

private theorem fourMass {i : ℕ} (hi : i < 2) (a b d e : ℕ) :
    mass (four a b d) (range (a+b+d+e)) i =
      2 * (if i = 0 then a*b+b*d+d*e else a*d+a*e+b*e) := by
  simp only [mass, crossHit hi]
  let row := fun p => ∑ y ∈ range (a+b+d+e), hit i p (part a b d y)
  rw [sumParts a b d e row]
  simp only [row, sumParts a b d e]
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;>
    norm_num [hit, betweenParts] <;> ring

/-- The edge colours 0 and 1 and the internal colours account for n − 2
distinct colours. The code uses the first vertices of parts 3 and 4 for 0 and 1. -/
private theorem fourPalette {a b d e : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e) :
    a+b+d+e ≤ (palette (four a b d) (range (a+b+d+e))).card + 2 := by
  let code := fun x : ℕ => if x = a+b then 0 else if x = a+b+d then 1 else x + 2
  have hcard : ((range (a+b+d+e)) \ {0,a}).card ≤
      (palette (four a b d) (range (a+b+d+e))).card := by
    apply card_le_card_of_injOn code
    · intro x hx
      simp only [mem_sdiff, mem_range, mem_insert, mem_singleton] at hx
      rw [mem_palette]
      have hz : part a b d 0 = 0 := by simp [part, ha]
      by_cases h2 : x = a+b
      · have ho : part a b d a = 1 := by simp [part, hb]
        refine ⟨0, mem_range.mpr (by omega), a, mem_range.mpr (by omega), by omega, ?_⟩
        simp [four, hz, ho, betweenParts, code, h2]
      by_cases h3 : x = a+b+d
      · have ht' : part a b d (a+b+d) = 3 := by
          unfold part
          split_ifs <;> omega
        refine ⟨0, mem_range.mpr (by omega), a+b+d, mem_range.mpr (by omega), by omega, ?_⟩
        simp only [code, if_neg h2, if_pos h3]
        norm_num [four, hz, ht', betweenParts]
      have hprev : part a b d (x-1) = part a b d x := by
        unfold part
        split_ifs <;> omega
      refine ⟨x-1, mem_range.mpr (by omega), x, mem_range.mpr (by omega), by omega, ?_⟩
      simp [four, hprev, max_eq_right (show x-1 ≤ x by omega), code, h2, h3]
    · intro x _ y _ h
      unfold code at h
      split_ifs at h <;> omega
  have hc := le_card_sdiff ({0,a} : Finset ℕ) (range (a+b+d+e))
  have hp := card_insert_le 0 ({a} : Finset ℕ)
  rw [card_range] at hc
  rw [card_singleton] at hp
  omega

private theorem countTests (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∑ x ∈ s, if p x then 1 else 0) = (s.filter p).card := by
  rw [← sum_filter, sum_const_nat (m := 1) (by intros; rfl), Nat.mul_one]

private theorem partSize (a b d e k : ℕ) :
    ((range (a+b+d+e)).filter (fun x => part a b d x = k)).card ≤
      max (max a b) (max d e) := by
  rw [← countTests, sumParts a b d e (fun p => if p = k then 1 else 0)]
  split_ifs <;> omega

private theorem samePartHit (a b d h x y : ℕ) :
    four a b d x y = h+2 ↔ part a b d x = part a b d y ∧ max x y = h := by
  by_cases same : part a b d x = part a b d y
  · simp [four, same]
  · simp only [four, same, if_false, false_and, iff_false]
    unfold betweenParts
    split <;> omega

/-- The colour h+2 occurs only on edges from h to earlier vertices in its own part. -/
private theorem internalMass (a b d h : ℕ) (s : Finset ℕ) (hh : h ∈ s) :
    mass (four a b d) s (h+2) =
      2 * (s.filter (fun x => x < h ∧ part a b d x = part a b d h)).card := by
  let p := fun x => x < h ∧ part a b d x = part a b d h
  let cost := fun x y => if x ≠ y ∧ four a b d x y = h+2 then 1 else 0
  let mark := fun x => if p x then 1 else 0
  have eq : ∀ x y, cost x y = (if x = h then mark y else 0) +
      (if y = h then mark x else 0) := by
    intro x y
    unfold cost mark p
    simp only [samePartHit]
    by_cases hx : x = h
    · subst x
      split_ifs <;> omega
    by_cases hy : y = h
    · subst y
      split_ifs <;> omega
    simp only [hx, hy, if_false]
    split_ifs <;> omega
  change (∑ x ∈ s, ∑ y ∈ s, cost x y) = 2 * (s.filter p).card
  have flip (x : ℕ) : (∑ y ∈ s, if y = h then mark x else 0) = mark x := by
    rw [sum_eq_single_of_mem h hh (by intro y _ hy; simp [hy]), if_pos rfl]
  simp only [eq, sum_add_distrib, flip]
  have total : (∑ x ∈ s, mark x) = (s.filter p).card := countTests s p
  rw [sum_eq_single_of_mem h hh (by intro x _ hx; simp [hx]), total]
  simp [total, two_mul]

private theorem smallMass (a b d e i : ℕ) (hi : 2 ≤ i) :
    mass (four a b d) (range (a+b+d+e)) i ≤ 2 * (max (max a b) (max d e) - 1) := by
  obtain ⟨h, rfl⟩ : ∃ h, i = h+2 := ⟨i-2, by omega⟩
  let s := range (a+b+d+e)
  by_cases hh : h ∈ s
  · rw [internalMass a b d h s hh]
    let p := fun x => x < h ∧ part a b d x = part a b d h
    have sub : insert h (s.filter p) ⊆ s.filter (fun x => part a b d x = part a b d h) := by
      refine insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hh, rfl⟩, ?_⟩
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.2⟩
    have bound := (card_le_card sub).trans (partSize a b d e (part a b d h))
    rw [card_insert_of_not_mem (by simp [p])] at bound
    change 2 * (s.filter p).card ≤ _
    omega
  · have big : a+b+d+e ≤ h := Nat.le_of_not_gt (fun hlt => hh (mem_range.mpr hlt))
    have hz : mass (four a b d) (range (a+b+d+e)) (h+2) = 0 := by
      apply sum_eq_zero
      intro x hx
      apply sum_eq_zero
      intro y hy
      rw [mem_range] at hx hy
      simp only [samePartHit]
      split_ifs <;> omega
    rw [hz]
    exact Nat.zero_le _

/-- A path and its complement prescribe the two large masses. All other
colours are stars within a single part. -/
theorem family {a b d e : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e) :
    ∃ (s : Finset ℕ) (c : ℕ → ℕ → ℕ), s.card = a+b+d+e ∧ Good c s ∧
    a+b+d+e ≤ (palette c s).card + 2 ∧ mass c s 0 = 2*(a*b+b*d+d*e) ∧
    mass c s 1 = 2*(a*d+a*e+b*e) ∧
    ∀ i, 2 ≤ i → mass c s i ≤ 2*(max (max a b) (max d e) - 1) := by
  refine ⟨range (a+b+d+e), four a b d, card_range _, fourGood _ _ _ _,
    fourPalette ha hb hd he, ?_, ?_, smallMass a b d e⟩
  · exact fourMass (i := 0) (by decide) a b d e
  · exact fourMass (i := 1) (by decide) a b d e


/-- The first example, with the labels of the star colours retained. -/
noncomputable def atNine : ℕ → ℕ → ℕ := four 1 1 4

noncomputable def nineMass (i : ℕ) : ℕ :=
  if i = 0 then 34 else if i = 1 then 20 else if i = 5 ∨ i = 9 then 2
  else if i = 6 ∨ i = 10 then 4 else if i = 7 then 6 else 0

theorem nine_data : Good atNine (range 9) ∧ 7 ≤ (palette atNine (range 9)).card ∧
    mass atNine (range 9) = nineMass := by
  have pal := fourPalette (a := 1) (b := 1) (d := 4) (e := 3)
    (by decide) (by decide) (by decide) (by decide)
  change 9 ≤ (palette atNine (range 9)).card + 2 at pal
  refine ⟨fourGood _ _ _ _, by omega, ?_⟩
  funext i
  by_cases hi : i < 11
  · have test : ∀ j ∈ range 11, mass atNine (range 9) j = nineMass j := by
      decide +kernel
    exact test i (mem_range.mpr hi)
  have hn : nineMass i = 0 := by unfold nineMass; split_ifs <;> omega
  rw [hn]
  apply sum_eq_zero
  intro x hx
  apply sum_eq_zero
  intro y hy
  rw [mem_range] at hx hy
  have hxy : atNine x y < i := by
    unfold atNine four betweenParts
    split_ifs <;> omega
  simp [hxy.ne]

end Boundary
