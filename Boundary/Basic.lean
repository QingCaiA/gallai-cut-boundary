import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A finite subset of the naturals labels the vertices. Edges are counted
in both directions. Diagonal entries have no effect on the distribution. -/
namespace Boundary
open Finset

variable {c : ℕ → ℕ → ℕ} {s a : Finset ℕ} {i : ℕ}

def Good (c : ℕ → ℕ → ℕ) (s : Finset ℕ) : Prop :=
  (∀ x ∈ s, ∀ y ∈ s, c x y = c y x) ∧
  (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, c x y = c x z ∨ c x y = c y z ∨ c x z = c y z)

noncomputable def palette (c : ℕ → ℕ → ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.biUnion fun x => (s.erase x).image (c x)

@[simp] theorem mem_palette :
    i ∈ palette c s ↔ ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ c x y = i := by
  simp [palette, and_comm, and_left_comm, and_assoc, ne_comm]

noncomputable def mass (c : ℕ → ℕ → ℕ) (s : Finset ℕ) (i : ℕ) : ℕ :=
  ∑ x ∈ s, ∑ y ∈ s, if x ≠ y ∧ c x y = i then 1 else 0

def Hom (c : ℕ → ℕ → ℕ) (s a : Finset ℕ) : Prop :=
  ∀ x ∈ a, ∀ y ∈ a, ∀ z ∈ s, z ∉ a → c x z = c y z

def PrimeBlock (c : ℕ → ℕ → ℕ) (s : Finset ℕ) : Prop :=
  ∀ a : Finset ℕ, a ⊆ s → 2 ≤ a.card → Hom c s a → a = s

theorem Good.restrict (hg : Good c s) (h : a ⊆ s) : Good c a :=
  ⟨fun x hx y hy => hg.1 x (h hx) y (h hy),
  fun x hx y hy z hz => hg.2 x (h hx) y (h hy) z (h hz)⟩

end Boundary
