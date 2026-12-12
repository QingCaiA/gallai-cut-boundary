import Boundary.Model

/-! Successful branches with exact budgets. The multiset records the orders
of the current cliques, including completed singletons. Each coordinate
of the remaining budget counts both orientations of every edge. -/

namespace Boundary

/-- With `largest = true`, Feffer–Fu–Yan Algorithm 2.2 selects a maximum
block. With `largest = false`, Wu–Yan Definition 4.2 allows any nontrivial
block. We name the smaller child first. The pre-step budget is the sum
of the post-step budget and the charge, so subtraction cannot underflow. -/
inductive Run (largest : Bool) : Multiset ℕ → (ℕ → ℕ) → Prop
  | done {s : Multiset ℕ} (finished : ∀ m ∈ s, m = 1) :
      Run largest s (fun _ => 0)
  | cut {s : Multiset ℕ} {x y : ℕ} {w : ℕ → ℕ} (j : ℕ)
      (pos : 0 < x) (order : x ≤ y)
      (pick : largest = true → ∀ m ∈ s, m ≤ x + y)
      (next : Run largest (x ::ₘ y ::ₘ s) w) :
      Run largest ((x+y) ::ₘ s) (fun i => w i + if j = i then 2*(x*y) else 0)

-- One cut expression per occurrence of a block, with the aggregate load
-- as last index. The first index counts the cuts yet to be executed.
private inductive Forest : ℕ → Multiset ℕ → (ℕ → ℕ) → Prop
  | empty : Forest 0 0 (fun _ => 0)
  | add {n k : ℕ} {s : Multiset ℕ} {u w : ℕ → ℕ}
      (tree : Model n u) (rest : Forest k s w) :
      Forest (n - 1 + k) (n ::ₘ s) (fun i => u i + w i)

variable {n k : ℕ} {s : Multiset ℕ} {w : ℕ → ℕ} {largest : Bool}

private theorem modelPositive (h : Model n w) : 0 < n := by
  induction h <;> omega

-- Equal-sized components can carry different loads. Extract one witness
-- for a specified size without indexing the loads by size.
private theorem takeTree (h : Forest k s w) (hn : n ∈ s) :
    ∃ t p u v, s = n ::ₘ t ∧ k = n - 1 + p ∧
      w = (fun i => u i + v i) ∧ Model n u ∧ Forest p t v := by
  induction h with
  | empty => simp at hn
  | @add m q t a b tree rest ih =>
    rcases Multiset.mem_cons.mp hn with hmn | ht
    · subst m
      exact ⟨t, q, a, b, rfl, rfl, rfl, tree, rest⟩
    · obtain ⟨r, p, u, v, he, hq, hb, model, forest⟩ := ih ht
      subst t q b
      refine ⟨m ::ₘ r, m - 1 + p, u, fun i => a i + v i,
        Multiset.cons_swap _ _ _, by omega, ?_, model, .add tree forest⟩
      funext i
      exact Nat.add_left_comm _ _ _

private theorem peel (h : Forest k (n ::ₘ s) w) :
    ∃ p u v, w = (fun i => u i + v i) ∧ Model n u ∧ Forest p s v := by
  obtain ⟨t, p, u, v, ht, _, he, tree, rest⟩ :=
    takeTree h (Multiset.mem_cons_self _ _)
  have eq := (Multiset.cons_inj_right n).mp ht
  subst t
  exact ⟨p, u, v, he, tree, rest⟩

private theorem leaves (hs : ∀ m ∈ s, m = 1) : Forest 0 s (fun _ => 0) := by
  induction s using Multiset.induction_on with
  | empty => exact .empty
  | cons n t ih =>
    have hn := hs n (Multiset.mem_cons_self _ _)
    subst n
    exact .add .leaf (ih fun m hm => hs m (Multiset.mem_cons_of_mem hm))

private theorem runForest (h : Run largest s w) : ∃ k, Forest k s w := by
  induction h with
  | done hs => exact ⟨0, leaves hs⟩
  | @cut t x y r j _ _ _ _ ih =>
    obtain ⟨_, forest⟩ := ih
    obtain ⟨_, u, w, hw, l, tail⟩ := peel forest
    obtain ⟨p, v, z, hz, rtree, rest⟩ := peel tail
    subst r w
    have eq : (fun i => u i + (v i + z i) + if j = i then 2*(x*y) else 0) =
        (fun i => (u i + v i + if j = i then 2*(x*y) else 0) + z i) := by
      funext i
      omega
    rw [eq]
    exact ⟨_, .add (.node j l rtree) rest⟩

-- In any nonterminal forest we can choose a largest nontrivial block.
private theorem selectBlock (h : Forest k s w) :
    ((∀ m ∈ s, m = 1) ∧ w = fun _ => 0) ∨
    ∃ n ∈ s, 2 ≤ n ∧ ∀ m ∈ s, m ≤ n := by
  induction h with
  | empty => exact Or.inl ⟨by simp, rfl⟩
  | @add m q t a b tree _ ih =>
    have pos := modelPositive tree
    rcases ih with ⟨one, zero⟩ | ⟨n, hn, two, greatest⟩
    · by_cases hm : m = 1
      · left
        refine ⟨?_, ?_⟩
        · intro x hx
          exact (Multiset.mem_cons.mp hx).elim (fun h => h.trans hm) (one x)
        · subst b
          cases tree with
          | leaf => rfl
          | node _ l r => have := modelPositive l; have := modelPositive r; omega
      · refine Or.inr ⟨m, Multiset.mem_cons_self _ _, by omega, ?_⟩
        intro x hx
        rcases Multiset.mem_cons.mp hx with e | h
        · exact e.le
        · rw [one x h]
          exact pos
    · right
      by_cases hnm : n ≤ m
      · refine ⟨m, Multiset.mem_cons_self _ _, by omega, ?_⟩
        intro x hx
        exact (Multiset.mem_cons.mp hx).elim (fun h => h.le)
          (fun h => (greatest x h).trans hnm)
      · refine ⟨n, Multiset.mem_cons_of_mem hn, two, ?_⟩
        intro x hx
        exact (Multiset.mem_cons.mp hx).elim (fun h => h.le.trans (by omega)) (greatest x)

private theorem forestRun (largest : Bool) (h : Forest k s w) : Run largest s w := by
  induction k using Nat.strong_induction_on generalizing s w with
  | h k ih =>
    rcases selectBlock h with ⟨one, rfl⟩ | ⟨n, hn, h2, greatest⟩
    · exact .done one
    obtain ⟨t, p, u, v, hst, hk, hw, tree, forest⟩ := takeTree h hn
    subst s w
    have pick : ∀ m ∈ t, m ≤ n := fun m hm => greatest m (Multiset.mem_cons_of_mem hm)
    cases tree with
    | leaf => contradiction
    | @node x y a b j l r =>
      have hx := modelPositive l
      have hy := modelPositive r
      have split := Forest.add l (.add r forest)
      have next := ih _ (by show x - 1 + (y - 1 + p) < k; omega) split
      have eq : (fun i => (a i + b i + if j = i then 2*(x*y) else 0) + v i) =
          (fun i => (a i + (b i + v i)) + if j = i then 2*(x*y) else 0) := by
        funext i
        omega
      rw [eq]
      rcases le_total x y with hxy | hyx
      · exact .cut j hx hxy (fun _ => pick) next
      · rw [Multiset.cons_swap] at next
        rw [Nat.add_comm x y, Nat.mul_comm x y]
        rw [Nat.add_comm x y] at pick
        exact .cut j hy hyx (fun _ => pick) next

/-- Exact success for either scheduling rule is equivalent to the same
binary cut expression. This asserts existence of a successful branch. -/
theorem schedule_iff (largest : Bool) {n : ℕ} {w : ℕ → ℕ} :
    Run largest {n} w ↔ Model n w := by
  constructor
  · intro h
    obtain ⟨k, forest⟩ := runForest h
    obtain ⟨p, u, v, hw, tree, rest⟩ := peel (s := 0) (n := n) forest
    have hv : v = fun _ => 0 := by
      rcases selectBlock rest with h | h
      · exact h.2
      · simp at h
    rw [hw, hv]
    exact tree
  · intro tree
    exact forestRun largest (.add tree .empty)

end Boundary
