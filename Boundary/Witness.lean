import Boundary.Root
import Boundary.Structural
import Boundary.Small
import Boundary.Obstruction
import Boundary.Family
import Boundary.Nine

/-! Only the number of edges of each colour is retained. -/
namespace Boundary
open Finset
variable {c : ℕ → ℕ → ℕ} {s : Finset ℕ} {n m r b : ℕ}

def CompleteAt (n : ℕ) : Prop :=
  ∀ (s : Finset ℕ) (c : ℕ → ℕ → ℕ), s.card = n → Good c s →
    ∃ d : ℕ → ℕ → ℕ, Good d s ∧ Binary d s ∧ mass d s = mass c s

def Gap (n k : ℕ) : Prop :=
  ∃ (s : Finset ℕ) (c : ℕ → ℕ → ℕ), s.card = n ∧ Good c s ∧
    (palette c s).card = k ∧
    ∀ (t : Finset ℕ) (d : ℕ → ℕ → ℕ), t.card = n → Binary d t → mass d t ≠ mass c s

theorem full_palette (hg : Good c s) (hs : s.Nonempty)
    (hk : s.card ≤ (palette c s).card + 1) : Binary c s := by
  obtain ⟨p,plan,le⟩ := structural hg hs (by omega)
  exact binary_of_zero plan hg (by omega)

theorem one_exception (hg : Good c s) (hs : s.Nonempty)
    (hk : s.card ≤ (palette c s).card + 2) (h : ¬ Model s.card (mass c s)) :
    (palette c s).card + 2 = s.card ∧ Plan c s 1 ∧ ¬ Plan c s 0 := by
  have no : ¬ Plan c s 0 := fun z => h (to_model (binary_of_zero z hg rfl))
  obtain ⟨p,plan,le⟩ := structural hg hs hk
  have pn : p ≠ 0 := fun e => no (e ▸ plan)
  exact ⟨by omega, (show p = 1 by omega) ▸ plan, no⟩

private theorem getProfile (hm : 0 < m) (hk : s.card ≤ (palette c s).card + 2)
    (hl : ∀ i, 2 ≤ i → mass c s i ≤ 2*(m-1)) (h : Model s.card (mass c s)) :
    ∃ p q, Profile m s.card (mass c s 0) (mass c s 1) p q ∧ p+q ≤ 3 := by
  obtain ⟨d,_,hd,eq⟩ := realize h (s := s) rfl
  have same : palette d s = palette c s := by
    ext i
    rw [mem_iff_mass, mem_iff_mass, eq]
  obtain ⟨p,q,hp,ct⟩ := extract hd hm (by rw [eq]; exact hl)
  rw [same] at ct
  rw [eq] at hp
  exact ⟨p,q,hp,by omega⟩

theorem obstruction (hm : 0 < m) (hk : s.card ≤ (palette c s).card + 2)
    (hr : mass c s 0 = 2*r) (hb : mass c s 1 = 2*b)
    (hl : ∀ i, 2 ≤ i → mass c s i ≤ 2*(m-1))
    (bad : Blocked s.card m r b) : ¬ Model s.card (mass c s) := by
  intro h
  obtain ⟨p,q,hp,ct⟩ := getProfile hm hk hl h
  rw [hr,hb] at hp
  exact blocked_profile hm ct hp bad

def Avoids (n : ℕ) (w : ℕ → ℕ) : Prop :=
  ∀ i x y : ℕ, 0 < x → 0 < y → x+y = n → w i ≠ 2*(x*y)

theorem first_witness : Good atNine (range 9) ∧ (palette atNine (range 9)).card = 7 ∧
    mass atNine (range 9) = nineMass ∧ ¬ Model 9 nineMass ∧ Avoids 9 nineMass := by
  obtain ⟨g,k,eq⟩ := nine_data
  have fail : ¬ Model (range 9).card (mass atNine (range 9)) := by
    intro h
    have hl : ∀ i, 2 ≤ i → mass atNine (range 9) i ≤ 2*(4-1) := by
      intro i hi
      rw [eq]
      unfold nineMass
      split_ifs <;> omega
    obtain ⟨p,q,hp,ct⟩ := getProfile (by decide : 0 < 4) (by rw [card_range]; omega) hl h
    rw [eq, card_range] at hp
    exact nine hp ct
  have h9 := card_range 9
  have k' := (one_exception g (by simp) (by omega) fail).1
  rw [eq, card_range] at fail
  refine ⟨g,by omega,eq,fail,?_⟩
  intro i x y hx hy hxy
  have h : x*y = 8 ∨ x*y = 14 ∨ x*y = 18 ∨ x*y = 20 := by
    have : ∀ u ∈ range 9, ∀ v ∈ range 9, 0 < u → 0 < v → u+v = 9 →
        u*v = 8 ∨ u*v = 14 ∨ u*v = 18 ∨ u*v = 20 := by decide +kernel
    exact this x (mem_range.mpr (by omega)) y (mem_range.mpr (by omega)) hx hy hxy
  unfold nineMass
  split_ifs <;> omega

private theorem avoid (hm : m < n) (hr : mass c s 0 = 2*r) (hb : mass c s 1 = 2*b)
    (hl : ∀ i, 2 ≤ i → mass c s i ≤ 2*(m-1))
    (bad : Blocked n m r b) : Avoids n (mass c s) := by
  intro i x y hx hy hxy
  have miss : x*y ≠ r ∧ x*y ≠ b := by
    rcases bad with ⟨a,d⟩ | ⟨_,_,_,a,d⟩
    · have h1 := mem_range.mpr (show x < n+1 by omega)
      have h2 := mem_range.mpr (show y < n+1 by omega)
      exact ⟨a x h1 y h2 hxy.le, d x h1 y h2 hxy.le⟩
    · exact ⟨a x y hxy, d x y hxy⟩
  by_cases hi : i = 0
  · rw [hi, hr]; omega
  by_cases hj : i = 1
  · rw [hj, hb]; omega
  have hmin : n ≤ x*y+1 := by nlinarith
  have := hl i (by omega)
  omega

theorem witnesses (hn : 9 ≤ n) :
    ∃ (s : Finset ℕ) (c : ℕ → ℕ → ℕ), s.card = n ∧ Good c s ∧
      (palette c s).card + 2 = n ∧ ¬ Model n (mass c s) ∧ Avoids n (mass c s) := by
  by_cases h9 : n = 9
  · subst n
    obtain ⟨g,k,eq,h,z⟩ := first_witness
    exact ⟨range 9,atNine,card_range _,g,by omega,eq.symm ▸ h,eq.symm ▸ z⟩
  obtain ⟨a,b,d,e,ha,hb,hd,he,sz,bad⟩ := templates (n := n) (by omega)
  obtain ⟨s,c,sc,g,k,red,blue,low⟩ := family ha hb hd he
  have sn : s.card = n := sc.trans sz
  have h := obstruction (by omega : 0 < max (max a b) (max d e)) (by omega) red blue low
    (by rw [sn]; exact bad)
  have ex := (one_exception g (card_pos.mp (by omega)) (by omega) h).1
  rw [sn] at h
  exact ⟨s,c,sn,g,by omega,h,avoid (by omega) red blue low bad⟩

end Boundary
