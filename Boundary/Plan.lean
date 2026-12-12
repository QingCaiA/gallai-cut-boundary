import Boundary.Basic

namespace Boundary

/-- Build a colouring by substituting at a vertex of a smaller colouring.
The index counts the four-vertex prime pieces. -/
inductive Plan (c : ℕ → ℕ → ℕ) : Finset ℕ → ℕ → Prop
  | single (x : ℕ) : Plan c {x} 0
  | pair {s : Finset ℕ} (hs : s.card = 2) : Plan c s 0
  | four {s : Finset ℕ} (hs : s.card = 4) (hp : PrimeBlock c s)
      (hc : (palette c s).card = 2) : Plan c s 1
  | splice {s a : Finset ℕ} {x p q : ℕ} (ha : a ⊆ s) (hx : x ∈ a) (hh : Hom c s a)
      (out : Plan c (insert x (s \ a)) p) (inside : Plan c a q) : Plan c s (p+q)

end Boundary
