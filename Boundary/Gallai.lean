import Boundary.Basic

/-! Connectivity proof of the two-colour bound on prime Gallai colourings.
Reachability uses the intersection of all sets closed under edges of one
colour. This avoids a choice of paths or an order on the components. -/

namespace Boundary
open Finset

variable {c : ℕ → ℕ → ℕ} {s : Finset ℕ} {i j k x y v : ℕ}

private def Reach (c : ℕ → ℕ → ℕ) (s : Finset ℕ) (i x y : ℕ) : Prop :=
  ∀ p : ℕ → Prop, p x → (∀ a ∈ s, ∀ b ∈ s, p a → c a b = i → p b) → p y

private def Linked (c : ℕ → ℕ → ℕ) (s : Finset ℕ) (i : ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, Reach c s i x y

private theorem stay : Reach c s i x x := fun _ h _ => h

private theorem step {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s)
    (h : Reach c s i x a) (he : c a b = i) : Reach c s i x b :=
  fun p px cl => cl a ha b hb (h p px cl) he

private theorem reversePath (hg : Good c s) (h : Reach c s i x y) : Reach c s i y x := by
  intro p py cl
  by_contra hn
  refine h (fun w => ¬ p w) hn ?_ py
  intro a ha b hb na he pb
  exact na (cl b hb a ha pb ((hg.1 b hb a ha).trans he))

private theorem follow {z : ℕ} (h : Reach c s i x y) (g : Reach c s i y z) :
    Reach c s i x z := fun p px cl => g p (h p px cl) cl

private theorem uniform (hg : Good c s) (hv : v ∈ s)
    (hn : ¬ Reach c s i x v) (h : Reach c s i x y) : c y v = c x v := by
  refine (h (fun z => Reach c s i x z ∧ c z v = c x v) ⟨stay, rfl⟩ ?_).2
  intro a ha b hb ha' he
  have rb := step ha hb ha'.1 he
  refine ⟨rb, ?_⟩
  rcases hg.2 a ha b hb v hv with e | e | e
  · exact (hn (step ha hv ha'.1 (e.symm.trans he))).elim
  · exact (hn (step hb hv rb (e.symm.trans he))).elim
  · exact e.symm.trans ha'.2

private theorem prime_linked (hg : Good c s) (hp : PrimeBlock c s)
    (hi : i ∈ palette c s) : Linked c s i := by
  classical
  obtain ⟨x, hx, y, hy, hxy, he⟩ := mem_palette.mp hi
  let S := s.filter (Reach c s i x)
  have hS : 2 ≤ S.card := by
    exact one_lt_card.mpr ⟨x, mem_filter.mpr ⟨hx, stay⟩,
      y, mem_filter.mpr ⟨hy, step hx hy stay he⟩, hxy⟩
  have hHom : Hom c s S := by
    intro a ha b hb z hz hn
    have nc : ¬ Reach c s i x z := fun h => hn (mem_filter.mpr ⟨hz, h⟩)
    exact (uniform hg hz nc (mem_filter.mp ha).2).trans
      (uniform hg hz nc (mem_filter.mp hb).2).symm
  have all : ∀ z ∈ s, Reach c s i x z := by
    intro z hz
    exact (mem_filter.mp (show z ∈ S from (hp S (filter_subset _ _) hS hHom).symm ▸ hz)).2
  exact fun a ha b hb => follow (reversePath hg (all a ha)) (all b hb)

private theorem linked_sees (hs : 2 ≤ s.card) (li : Linked c s i) (hv : v ∈ s) :
    ∃ y ∈ s.erase v, c v y = i := by
  by_contra hn
  have all : ∀ y ∈ s, y = v := by
    intro y hy
    refine li v hv y hy (fun w => w = v) rfl ?_
    intro a _ b hb e he
    subst a
    by_contra h
    exact hn ⟨b, mem_erase.mpr ⟨h, hb⟩, he⟩
  obtain ⟨a, ha, b, hb, h⟩ := one_lt_card.mp hs
  exact h ((all a ha).trans (all b hb).symm)

theorem prime_sees (hg : Good c s) (hp : PrimeBlock c s)
    (hv : v ∈ s) (hi : i ∈ palette c s) : ∃ y ∈ s.erase v, c v y = i := by
  obtain ⟨a, ha, b, hb, hn, _⟩ := mem_palette.mp hi
  exact linked_sees (one_lt_card.mpr ⟨a, ha, b, hb, hn⟩) (prime_linked hg hp hi) hv

-- In colour i, remove v. If x saw v in another colour, then x sees
-- every other component of the deletion in that same colour.
private theorem across (hg : Good c s) (li : Linked c s i) (hv : v ∈ s)
    (hx : x ∈ s.erase v) (hxi : c v x ≠ i) (hy : y ∈ s.erase v)
    (hn : ¬ Reach c (s.erase v) i x y) : c x y = c v x := by
  have xs := (mem_erase.mp hx).2
  have xv := hg.1 x xs v hv
  refine li v hv y (mem_erase.mp hy).2
    (fun z => ¬ Reach c (s.erase v) i x z → c x z = c v x) (fun _ => xv) ?_ hn
  intro a ha b hb pa he nb
  by_cases be : b = v
  · exact be.symm ▸ xv
  have bt := mem_erase.mpr ⟨be, hb⟩
  have xa : c x a = c v x := by
    by_cases ae : a = v
    · exact ae.symm ▸ xv
    exact pa fun ra => nb (step (mem_erase.mpr ⟨ae, ha⟩) bt ra he)
  rcases hg.2 x xs a ha b hb with e | e | e
  · exact e.symm.trans xa
  · exact (hxi (xa.symm.trans (e.trans he))).elim
  · exact (nb (step hx bt stay (e.trans he))).elim

-- Two neighbours at v in two other colours preclude disconnection.
private theorem deleteVertex (hg : Good c s) (li : Linked c s i) (hv : v ∈ s)
    (hx : x ∈ s.erase v) (hy : y ∈ s.erase v)
    (hxi : c v x ≠ i) (hyi : c v y ≠ i) (hxy : c v x ≠ c v y) :
    Linked c (s.erase v) i := by
  have ht := hg.restrict (erase_subset v s)
  have path : Reach c (s.erase v) i x y := by
    by_contra hn
    have hyx : ¬ Reach c (s.erase v) i y x := fun h => hn (reversePath ht h)
    rw [← across hg li hv hx hxi hy hn, ← across hg li hv hy hyi hx hyx] at hxy
    exact hxy (ht.1 x hx y hy)
  have all : ∀ z ∈ s.erase v, Reach c (s.erase v) i x z := by
    intro z hz
    by_contra hn
    have hyz : ¬ Reach c (s.erase v) i y z := fun h => hn (follow path h)
    rw [← across hg li hv hx hxi hz hn, ← across hg li hv hy hyi hz hyz] at hxy
    exact hxy (uniform ht hz hn path).symm
  exact fun a ha b hb => follow (reversePath ht (all a ha)) (all b hb)

private theorem noThree (hg : Good c s) (hs : 2 ≤ s.card)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (li : Linked c s i) (lj : Linked c s j) (lk : Linked c s k) : False := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < s.card by omega)
    obtain ⟨a, ha, va⟩ := linked_sees hs li hv
    obtain ⟨b, hb, vb⟩ := linked_sees hs lj hv
    obtain ⟨d, hd, vd⟩ := linked_sees hs lk hv
    have ab : a ≠ b := by rintro rfl; exact hij (va.symm.trans vb)
    have ht : 2 ≤ (s.erase v).card := one_lt_card.mpr ⟨a, ha, b, hb, ab⟩
    refine ih (s.erase v) (erase_ssubset hv) (hg.restrict (erase_subset _ _)) ht ?_ ?_ ?_
    · exact deleteVertex hg li hv hb hd (by rwa [vb, ne_comm]) (by rwa [vd, ne_comm])
        (by rwa [vb, vd])
    · exact deleteVertex hg lj hv ha hd (by rwa [va]) (by rwa [vd, ne_comm])
        (by rwa [va, vd])
    · exact deleteVertex hg lk hv ha hb (by rwa [va]) (by rwa [vb]) (by rwa [va, vb])

theorem prime_two (hg : Good c s) (hp : PrimeBlock c s) : (palette c s).card ≤ 2 := by
  by_contra! h
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := two_lt_card.mp h
  obtain ⟨x, hx, y, hy, hn, _⟩ := mem_palette.mp ha
  exact noThree hg (one_lt_card.mpr ⟨x, hx, y, hy, hn⟩) hab had hbd
    (prime_linked hg hp ha) (prime_linked hg hp hb) (prime_linked hg hp hd)

end Boundary
