import Boundary.Arithmetic
import Boundary.Profile

namespace Boundary

variable {m n r b p q : ℕ}

private theorem flipProfile (h : Profile m n r b p q) : Profile m n b r q p := by
  induction h with
  | leaf => exact .leaf
  | join i j one lim _ _ l r => exact .join j i (by omega) (by omega) l r

private theorem blank (h : Profile m n r b p q) (hp : p = 0) : r = 0 := by
  induction h with
  | leaf => rfl
  | join i j _ _ _ _ l r =>
    rw [l (by omega), r (by omega), show i = 0 by omega]
    simp

private theorem capacity (h : Profile m n r b p q) (hm : 0 < m) :
    n ≤ (p+q+1)*m := by
  induction h with
  | leaf => simpa using hm
  | @join x y a c f g d e u v i j one lim _ _ l r =>
    by_cases hz : i+j = 0
    · exact (lim hz).trans (Nat.le_mul_of_pos_left _ (by omega))
    · have he : f+u+i+(g+v+j)+1 = (f+g+1)+(u+v+1) := by omega
      rw [he, add_mul]
      exact Nat.add_le_add l r

/-- A unique red cut is a rectangle. With at most one blue cut in
the same subtree one of its sides is at most m and the other at most 2m. -/
private theorem rectangle (h : Profile m n r b p q) (hp : p = 1) (hm : 0 < m) :
    ∃ x y : ℕ, x+y ≤ n ∧ 2*(x*y) = r ∧ (q ≤ 1 → x*y ≤ 2*m^2) := by
  induction h with
  | leaf => contradiction
  | @join x y a c f g d e u v i j one lim left right l r =>
    by_cases hi : i = 1
    · have hf : f = 0 := by omega
      have hu : u = 0 := by omega
      refine ⟨x,y, le_rfl, by simp [blank left hf, blank right hu, hi], ?_⟩
      intro hq
      have hx := capacity left hm
      have hy := capacity right hm
      have : g = 0 ∨ v = 0 := by omega
      rcases this with hg | hv
      · have g₁ : x ≤ m := by simpa [hf,hg] using hx
        have g₂ : y ≤ 2*m := hy.trans (Nat.mul_le_mul_right _ (by omega))
        nlinarith [Nat.mul_le_mul g₁ g₂]
      · have g₁ : y ≤ m := by simpa [hu,hv] using hy
        have g₂ : x ≤ 2*m := hx.trans (Nat.mul_le_mul_right _ (by omega))
        nlinarith [Nat.mul_le_mul g₂ g₁]
    have h0 : i = 0 := by omega
    by_cases hf : f = 1
    · obtain ⟨z,w,s,t,k⟩ := l hf
      exact ⟨z,w,by omega,by simpa [blank right (by omega), h0] using t,fun hq => k (by omega)⟩
    · obtain ⟨z,w,s,t,k⟩ := r (by omega)
      exact ⟨z,w,by omega,by simpa [blank left (by omega), h0] using t,fun hq => k (by omega)⟩

private theorem twoCuts {a : ℕ} (h : Profile m n r b p q) (hm : 0 < m)
    (hs : 2*a = r) (bad : NonFactor n a) : 2 ≤ p := by
  by_contra! hp
  have hn : a ≠ 0 := by
    have := bad 0 (by simp) 0 (by simp) (by omega)
    omega
  have hp1 : p = 1 := by
    have := blank h
    omega
  obtain ⟨x,y,xy,eq,_⟩ := rectangle h hp1 hm
  exact bad x (Finset.mem_range.mpr (by omega)) y (Finset.mem_range.mpr (by omega))
    xy (by omega)

private theorem smallSubtree (h : Profile m n r b p q) (hm : 0 < m)
    (hp : p ≤ 1) (hq : q ≤ 1) : r ≤ 2*(2*m^2) := by
  by_cases hz : p = 0
  · rw [blank h hz]; omega
  obtain ⟨x,y,_,eq,bound⟩ := rectangle h (by omega) hm
  have := bound hq
  omega

private theorem rootGap {a d : ℕ} (h : Profile m n r b p q)
    (ht : p+q ≤ 3) (hm : 0 < m) (hn : m < n)
    (hr : 2*a = r) (hb : 2*d = b) (ha : 2*m^2 < a) (hd : 2*m^2 < d)
    (mr : MissRoot n a) (mb : MissRoot n d) : False := by
  cases h with
  | leaf => omega
  | @join x y f g l k t e u v i j one lim left right =>
    have h1 : i = 1 ∧ j = 0 ∨ i = 0 ∧ j = 1 := by omega
    have z1 := blank left
    have z2 := blank right
    have z3 := blank (flipProfile left)
    have z4 := blank (flipProfile right)
    have nr := mr x y rfl
    have nb := mb x y rfl
    rcases h1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp only [one_mul,zero_mul] at hr hb
      have hL := smallSubtree (flipProfile left) hm (by omega) (by omega)
      have hR := smallSubtree (flipProfile right) hm (by omega) (by omega)
      omega
    · simp only [one_mul,zero_mul] at hr hb
      have hL := smallSubtree left hm (by omega) (by omega)
      have hR := smallSubtree right hm (by omega) (by omega)
      omega

theorem blocked_profile (hm : 0 < m) (ht : p+q ≤ 3) (h : Profile m n (2*r) (2*b) p q)
    (bad : Blocked n m r b) : False := by
  rcases bad with ⟨hr,hb⟩ | ⟨hn,hr,hb,mr,mb⟩
  · have := twoCuts h hm rfl hr
    have := twoCuts (flipProfile h) hm rfl hb
    omega
  · exact rootGap h ht hm hn rfl rfl hr hb mr mb

end Boundary
