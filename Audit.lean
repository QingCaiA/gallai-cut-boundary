import Boundary
import Lean

open Lean

set_option pp.funBinderTypes true
#print Boundary.Good
#print Boundary.palette
#print Boundary.mass
#print Boundary.Hom
#print Boundary.PrimeBlock
#print Boundary.Binary
#print Boundary.Plan
#print Boundary.Model
#print Boundary.Run
#print Boundary.Profile
#print Boundary.load
#print Boundary.NonFactor
#print Boundary.MissRoot
#print Boundary.Blocked
#print Boundary.atNine
#print Boundary.nineMass
#print Boundary.CompleteAt
#print Boundary.Gap
#print Boundary.Avoids

-- Boundary.lean
#check Boundary.sharp_palette
#print axioms Boundary.sharp_palette
#check Boundary.forced_robust
#print axioms Boundary.forced_robust
#check Boundary.boundary
#print axioms Boundary.boundary
#check Boundary.threshold
#print axioms Boundary.threshold
#check Boundary.first_forces
#print axioms Boundary.first_forces

#check Boundary.algorithm_boundary
#print axioms Boundary.algorithm_boundary
#check Boundary.first_irreducible
#print axioms Boundary.first_irreducible

-- Algorithm.lean
#check Boundary.schedule_iff
#print axioms Boundary.schedule_iff

-- Arithmetic.lean
#check Boundary.templates
#print axioms Boundary.templates

-- Basic.lean
#check Boundary.mem_palette
#print axioms Boundary.mem_palette
#check Boundary.Good.restrict
#print axioms Boundary.Good.restrict

-- Binary.lean
#check Boundary.Binary.nonempty
#print axioms Boundary.Binary.nonempty
#check Boundary.binary_of_zero
#print axioms Boundary.binary_of_zero

-- Counting.lean
#check Boundary.mem_iff_mass
#print axioms Boundary.mem_iff_mass
#check Boundary.mass_union
#print axioms Boundary.mass_union
#check Boundary.extract
#print axioms Boundary.extract

-- Family.lean
#check Boundary.family
#print axioms Boundary.family
#check Boundary.nine_data
#print axioms Boundary.nine_data

-- Gallai.lean
#check Boundary.prime_sees
#print axioms Boundary.prime_sees
#check Boundary.prime_two
#print axioms Boundary.prime_two

-- Many.lean
#check Boundary.many
#print axioms Boundary.many

-- Model.lean

-- Nine.lean
#check Boundary.nine
#print axioms Boundary.nine

-- Obstruction.lean
#check Boundary.blocked_profile
#print axioms Boundary.blocked_profile

-- Path.lean
#check Boundary.small_prime
#print axioms Boundary.small_prime

-- Plan.lean

-- Primitive.lean
#check Boundary.prime_density
#print axioms Boundary.prime_density
#check Boundary.noSmallPalette
#print axioms Boundary.noSmallPalette
#check Boundary.primitive
#print axioms Boundary.primitive
#check Boundary.primitive_p4
#print axioms Boundary.primitive_p4

-- Profile.lean

-- Realize.lean
#check Boundary.Binary.good
#print axioms Boundary.Binary.good
#check Boundary.to_model
#print axioms Boundary.to_model
#check Boundary.realize
#print axioms Boundary.realize

-- Repair.lean
#check Boundary.repair
#print axioms Boundary.repair

-- Root.lean
#check Boundary.no_cut
#print axioms Boundary.no_cut

-- Small.lean
#check Boundary.weighted_small
#print axioms Boundary.weighted_small
#check Boundary.small_model
#print axioms Boundary.small_model

-- Structural.lean
#check Boundary.color_bound
#print axioms Boundary.color_bound
#check Boundary.structural
#print axioms Boundary.structural

-- Totals.lean
#check Boundary.totals
#print axioms Boundary.totals

-- Weights.lean
#check Boundary.sum_splice
#print axioms Boundary.sum_splice
#check Boundary.load_splice
#print axioms Boundary.load_splice

-- Witness.lean
#check Boundary.full_palette
#print axioms Boundary.full_palette
#check Boundary.one_exception
#print axioms Boundary.one_exception
#check Boundary.obstruction
#print axioms Boundary.obstruction
#check Boundary.first_witness
#print axioms Boundary.first_witness
#check Boundary.witnesses
#print axioms Boundary.witnesses

run_cmd do
  let env ← getEnv
  let mut names : Std.HashSet Name := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`Boundary).isPrefixOf name then
      for n in data.constNames do names := names.insert n
  if names.size == 0 then throwError "No local declarations"
  let visit : CollectAxioms.M Unit := names.toArray.forM CollectAxioms.collect
  let (_, state) := (visit.run env).run {}
  for n in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "Unexpected axiom {n}"
  logInfo m!"PASS transitive axiom audit for {names.size} declarations, union {state.axioms}"
