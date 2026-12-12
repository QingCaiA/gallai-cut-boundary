import Boundary.Basic

namespace Boundary

/-- Directed colour loads after expanding vertex x to w x vertices
with internal masses f x. -/
noncomputable def load (c : ℕ → ℕ → ℕ) (s : Finset ℕ) (w : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (i : ℕ) : ℕ :=
  (∑ x ∈ s, f x i) + ∑ x ∈ s, ∑ y ∈ s, if x ≠ y ∧ c x y = i then w x * w y else 0

/-- The numerical version of binary cuts. -/
inductive Model : ℕ → (ℕ → ℕ) → Prop
  | leaf : Model 1 (fun _ => 0)
  | node {x y : ℕ} {u v : ℕ → ℕ} (j : ℕ) (l : Model x u) (r : Model y v) :
      Model (x+y) (fun i => u i + v i + if j = i then 2*(x*y) else 0)

end Boundary
