import Boundary.Many
import Boundary.Path
import Boundary.Totals
import Boundary.Weights
import Boundary.Realize

namespace Boundary
open Finset

variable {c : ℕ → ℕ → ℕ} {s : Finset ℕ}

/-- Reassemble weighted leaves by binary cuts while retaining all their
internal masses, even when the internal and external labels overlap. -/
theorem weighted_small (hg : Good c s) (hs : s.Nonempty)
    (w : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (hw : ∀ x ∈ s, 0 < w x)
    (hf : ∀ x ∈ s, Model (w x) (f x)) (hn : (∑ x ∈ s, w x) ≤ 8) :
    Model (∑ x ∈ s, w x) (load c s w f) := by
  induction s using Finset.strongInductionOn generalizing w f with
  | _ s ih =>
    by_cases hp : PrimeBlock c s
    · by_cases hk : s.card ≤ 4
      · exact small_prime hg hp hs hk hw hf hn
      · obtain ⟨r,t,a,b,eq,ld⟩ := totals hg (prime_two hg hp) w f
        rw [ld]
        exact many (by omega) hw hf hn eq
    · unfold PrimeBlock at hp
      push_neg at hp
      obtain ⟨a, ha, h2, hh, hne⟩ := hp
      have na : a.Nonempty := card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := na
      let b := insert x (s \ a)
      have hb : b ⊆ s := insert_subset_iff.mpr ⟨ha hx, sdiff_subset⟩
      have nb : b.Nonempty := ⟨x, mem_insert_self _ _⟩
      have counts : b.card + a.card = s.card + 1 := by
        dsimp [b]
        rw [card_insert_of_not_mem (not_mem_sdiff_of_mem_right hx)]
        have := card_sdiff_add_card_eq_card ha
        omega
      have asub : a ⊂ s := ⟨ha, fun h => hne (Subset.antisymm ha h)⟩
      have bsub : b ⊂ s := by
        refine ⟨hb, fun h => ?_⟩
        have := card_le_card h
        omega
      have hsum := sum_le_sum_of_subset ha (f := w)
      have hpw : 0 < ∑ z ∈ a, w z :=
        lt_of_lt_of_le (hw x (ha hx)) (single_le_sum (fun _ _ => Nat.zero_le _) hx)
      have inside := ih a asub (hg.restrict ha) ⟨x,hx⟩ w f
        (fun _ h => hw _ (ha h)) (fun _ h => hf _ (ha h)) (hsum.trans hn)
      rw [load_splice hg ha hx hh w f, sum_splice ha hx w]
      refine ih b bsub (hg.restrict hb) nb _ _ ?_ ?_ ?_
      · intro y hy
        split
        · exact hpw
        · exact hw y (hb hy)
      · intro y hy
        split
        · exact inside
        · exact hf y (hb hy)
      · rwa [← sum_splice ha hx w]

theorem small_model (hg : Good c s) (hs : s.Nonempty) (hn : s.card ≤ 8) :
    Model s.card (mass c s) := by
  have h := weighted_small hg hs (fun _ => 1) (fun _ _ => 0)
    (by simp) (fun _ _ => .leaf) (by simpa using hn)
  have eq : load c s (fun _ => 1) (fun _ _ => 0) = mass c s := by
    funext i
    simp [load, mass]
  simpa [eq] using h

end Boundary
