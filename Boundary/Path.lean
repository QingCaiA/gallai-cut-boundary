import Boundary.Primitive
import Boundary.Repair

namespace Boundary
open Finset

variable {c : ℕ → ℕ → ℕ} {s : Finset ℕ} {w : ℕ → ℕ} {f : ℕ → ℕ → ℕ}

private theorem distinct {a b d e : ℕ} (h : ({a,b,d,e} : Finset ℕ).card = 4) :
    a ≠ b ∧ a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e ∧ d ≠ e := by
  have step {x : ℕ} {u : Finset ℕ} {k : ℕ} (hu : u.card ≤ k)
      (hc : (insert x u).card = k + 1) : x ∉ u ∧ u.card = k := by
    by_cases hx : x ∈ u
    · rw [insert_eq_of_mem hx] at hc
      omega
    · rw [card_insert_of_not_mem hx] at hc
      exact ⟨hx, by omega⟩
  obtain ⟨ha,h₃⟩ := step card_le_three h
  obtain ⟨hb,h₂⟩ := step card_le_two h₃
  obtain ⟨hd,_⟩ := step (card_singleton e).le h₂
  simp only [mem_insert, mem_singleton, not_or] at ha hb hd
  exact ⟨ha.1,ha.2.1,ha.2.2,hb.1,hb.2,hd⟩

theorem small_prime (hg : Good c s) (hp : PrimeBlock c s) (hs : s.Nonempty)
    (hk : s.card ≤ 4) (hw : ∀ x ∈ s, 0 < w x)
    (hf : ∀ x ∈ s, Model (w x) (f x)) (hn : (∑ x ∈ s, w x) ≤ 8) :
    Model (∑ x ∈ s, w x) (load c s w f) := by
  have pos := card_pos.mpr hs
  by_cases h1 : s.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp h1
    have eq : load c {x} w f = f x := by funext i; simp [load]
    rw [eq, sum_singleton]
    exact hf x (by simp)
  by_cases h2 : s.card = 2
  · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp h2
    have he := hg.1 y (by simp) x (by simp)
    convert Model.node (c x y) (hf x (by simp)) (hf y (by simp)) using 1
    · simp [hxy]
    · funext i
      simp [load, hxy, hxy.symm, he]
      split_ifs <;> ring
  have h3 : 3 ≤ s.card := by omega
  have low := noSmallPalette hp h3
  have hr : s.card ≤ (palette c s).card + 2 := by omega
  have four := (primitive hg hp h3 hr).1
  obtain ⟨a,b,d,e,r,t,rfl,_,ab,bd,de,ad,ae,be⟩ := primitive_p4 hg hp h3 hr
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := distinct four
  have sum : (∑ x ∈ ({a,b,d,e} : Finset ℕ), w x) = w a + w b + w d + w e := by
    simp [h1,h2,h3,h4,h5,h6,add_assoc]
  rw [sum] at hn ⊢
  have ba := (hg.1 b (by simp) a (by simp)).trans ab
  have db := (hg.1 d (by simp) b (by simp)).trans bd
  have ed := (hg.1 e (by simp) d (by simp)).trans de
  have da := (hg.1 d (by simp) a (by simp)).trans ad
  have ea := (hg.1 e (by simp) a (by simp)).trans ae
  have eb := (hg.1 e (by simp) b (by simp)).trans be
  have fix := repair (r := r) (t := t) (hw a (by simp)) (hw b (by simp))
    (hw d (by simp)) (hw e (by simp)) hn
    (hf a (by simp)) (hf b (by simp)) (hf d (by simp)) (hf e (by simp))
  convert fix using 1
  funext i
  simp [load,h1,h2,h3,h4,h5,h6,h1.symm,h2.symm,h3.symm,h4.symm,h5.symm,h6.symm,
    ab,bd,de,ad,ae,be,ba,db,ed,da,ea,eb]
  split_ifs <;> ring

end Boundary
