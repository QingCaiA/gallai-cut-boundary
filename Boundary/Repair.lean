import Boundary.Model

/-! Rebuilding small weighted two-colour paths using just three binary cuts. -/
namespace Boundary

/-- Each equality puts the entire path colour on a single cut. The two
other cuts in the selected tree then have the complementary total. -/
private def Fits (a b d e : ℕ) : Prop :=
  let z := a*b + b*d + d*e
  z = a*d ∨ z = b*(a+d+e) ∨ z = a*(b+d) ∨ z = (a+b)*(d+e) ∨ z = a*(d+e)

private noncomputable instance (a b d e : ℕ) : Decidable (Fits a b d e) := by
  unfold Fits
  infer_instance

private theorem covered {a b d e : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (he : 0 < e) (hs : a+b+d+e ≤ 8) :
    Fits a b d e ∨ Fits d a e b ∨ Fits e d b a ∨ Fits b e a d := by
  have cert : ∀ x ∈ Finset.range 6, ∀ y ∈ Finset.range 6, ∀ z ∈ Finset.range 6,
      ∀ w ∈ Finset.range 6, 0 < x → 0 < y → 0 < z → 0 < w → x+y+z+w ≤ 8 →
      Fits x y z w ∨ Fits z x w y ∨ Fits w z y x ∨ Fits y w x z := by
    decide +kernel
  exact cert a (Finset.mem_range.mpr (by omega)) b (Finset.mem_range.mpr (by omega))
    d (Finset.mem_range.mpr (by omega)) e (Finset.mem_range.mpr (by omega)) ha hb hd he hs

private def Repairable (a b d e : ℕ) : Prop :=
  ∀ (r t : ℕ) {A B D E : ℕ → ℕ}, Model a A → Model b B → Model d D → Model e E →
    Model (a+b+d+e) (fun i => A i + B i + D i + E i +
      (if r = i then 2*(a*b+b*d+d*e) else 0) + (if t = i then 2*(a*d+a*e+b*e) else 0))

/-- The complement of a four-vertex path is the path in order d,a,e,b. -/
private theorem rotate {a b d e : ℕ} (h : Repairable d a e b) : Repairable a b d e := by
  intro r t A B D E ma mb md me
  convert h t r md ma me mb using 1
  · ring
  · funext i
    split_ifs <;> ring

set_option maxHeartbeats 500000 in
private theorem build {a b d e : ℕ} (h : Fits a b d e) : Repairable a b d e := by
  intro r t A B D E ma mb md me
  rcases h with h | h | h | h | h
  · convert Model.node t (Model.node r ma md) (Model.node t mb me) using 1
    · ring
    · funext i
      split_ifs <;> nlinarith only [h]
  · convert Model.node r mb (Model.node t (Model.node t ma md) me) using 1
    · ring
    · funext i
      split_ifs <;> nlinarith only [h]
  · convert Model.node t (Model.node r ma (Model.node t mb md)) me using 1
    · ring
    · funext i
      split_ifs <;> nlinarith only [h]
  · convert Model.node r (Model.node t ma mb) (Model.node t md me) using 1
    · ring
    · funext i
      split_ifs <;> nlinarith only [h]
  · convert Model.node t (Model.node r ma (Model.node t md me)) mb using 1
    · ring
    · funext i
      split_ifs <;> nlinarith only [h]

theorem repair {a b d e r t : ℕ} {A B D E : ℕ → ℕ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e) (hs : a+b+d+e ≤ 8)
    (ma : Model a A) (mb : Model b B) (md : Model d D) (me : Model e E) :
    Model (a+b+d+e) (fun i => A i + B i + D i + E i +
      (if r = i then 2*(a*b+b*d+d*e) else 0) + (if t = i then 2*(a*d+a*e+b*e) else 0)) := by
  have h : Repairable a b d e := by
    rcases covered ha hb hd he hs with p | p | p | p
    · exact build p
    · exact rotate (build p)
    · exact rotate (rotate (build p))
    · exact rotate (rotate (rotate (build p)))
  exact h r t ma mb md me

end Boundary
