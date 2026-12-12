import Boundary.Basic

namespace Boundary

/-- A relaxation tracking order, two directed edge counts, and the numbers
of cuts contributing to those counts. A cut of any other colour can only
occur on at most m vertices. -/
inductive Profile (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | leaf : Profile m 1 0 0 0 0
  | join {x y r b p q s d u v : ℕ} (i j : ℕ)
      (one : i+j ≤ 1) (limit : i+j = 0 → x+y ≤ m)
      (left : Profile m x r b p q) (right : Profile m y s d u v) :
      Profile m (x+y) (r+s+i*(2*(x*y))) (b+d+j*(2*(x*y))) (p+u+i) (q+v+j)

end Boundary
