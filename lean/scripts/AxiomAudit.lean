import Kepler.Statement
import Kepler.Final

-- Axiom audit: every exported theorem must depend ONLY on Lean's standard axioms
-- `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `native_decide`).
#print axioms Kepler.Packing.finite_inter_ball
#print axioms Kepler.the_kepler_conjecture_e2e
#print axioms Kepler.the_kepler_conjecture
#print axioms Kepler.spherePackingConstant_three_eq
#print axioms Kepler.leanEval_delta_three_eq
