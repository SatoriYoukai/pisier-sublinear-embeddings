import Pisier
import Frame.Equation

/-! Audit entry point for the separate deterministic frame extension. -/

#print Pisier.ScalarInput
#print Pisier.ScalarSystems
#print Pisier.ScalarBounds
#print Pisier.FlatFrame
#print Pisier.EquationR
#check Pisier.assemble
#check Pisier.frame_from_scalar
#check Pisier.array_of_scalar
#check Pisier.equationR_of_scalar

#print axioms Pisier.act_mul
#print axioms Pisier.representation
#print axioms Pisier.samples_card
#print axioms Pisier.samples_mean
#print axioms Pisier.stacked_energy
#print axioms Pisier.frame_gram
#print axioms Pisier.frameNormalizer_spec
#print axioms Pisier.normalize_stack
#print axioms Pisier.initial_bounds
#print axioms Pisier.nuclear_real_smul
#print axioms Pisier.stacked_trace
#print axioms Pisier.frameConstant_pos
#print axioms Pisier.frameConstant_explicit
#print axioms Pisier.assemble
#print axioms Pisier.FlatFrame.reindex
#print axioms Pisier.ScalarBounds.toLayer
#print axioms Pisier.frame_from_scalar
#print axioms Pisier.rowSize_spec
#print axioms Pisier.sampleCount_le
#print axioms Pisier.array_of_scalar
#print axioms Pisier.nuclear_eq_trace_abs
#print axioms Pisier.FlatFrame.equationR
#print axioms Pisier.equationR_of_scalar
