import Scalar
import Transfer.Theorem

/-! Entry point for the finite-matrix theorem with exact sublinear dimension. -/

#print Pisier.act
#print Pisier.Transfer.power
#print Pisier.Transfer.moment
#print Pisier.Transfer.row
#print Pisier.Transfer.col
#print Pisier.Transfer.rowNorm
#print Pisier.Transfer.colNorm
#print Pisier.Transfer.Kq
#print Pisier.Transfer.loss
#check Pisier.Transfer.act_entry
#check Pisier.Transfer.forward
#check Pisier.Transfer.reverse_bound
#check Pisier.Transfer.sublinear_embedding

#print axioms Pisier.Transfer.power_eq_sum
#print axioms Pisier.Transfer.moment_eq
#print axioms Pisier.Transfer.power_mono
#print axioms Pisier.Transfer.moment_star
#print axioms Pisier.Transfer.power_concave
#print axioms Pisier.Transfer.moment_jensen
#print axioms Pisier.Transfer.moment_add
#print axioms Pisier.Transfer.act_gram
#print axioms Pisier.Transfer.forward
#print axioms Pisier.Transfer.regular_min
#print axioms Pisier.Transfer.quad_trace_bound
#print axioms Pisier.Transfer.quad_weight_min
#print axioms Pisier.Transfer.quad_stationary
#print axioms Pisier.Transfer.smooth_of_min
#print axioms Pisier.Transfer.smooth_limit
#print axioms Pisier.Transfer.factor_exists
#print axioms Pisier.Transfer.factor_Kq
#print axioms Pisier.Transfer.projection_range
#print axioms Pisier.Transfer.projected
#print axioms Pisier.Transfer.polar_exists
#print axioms Pisier.Transfer.nuclear_add
#print axioms Pisier.Transfer.nuclear_sylvester
#print axioms Pisier.Transfer.count_spectral_cut
#print axioms Pisier.Transfer.nuclear_compress
#print axioms Pisier.Transfer.bands
#print axioms Pisier.Transfer.band_hs
#print axioms Pisier.Transfer.level_point
#print axioms Pisier.Transfer.level_average
#print axioms Pisier.Transfer.compression
#print axioms Pisier.Transfer.crossing
#print axioms Pisier.Transfer.layer_cake
#print axioms Pisier.Transfer.factor_transpose
#print axioms Pisier.Transfer.act_transpose
#print axioms Pisier.Transfer.moment_transpose
#print axioms Pisier.Transfer.coupled
#print axioms Pisier.Transfer.loss_ge_one
#print axioms Pisier.Transfer.absorb
#print axioms Pisier.Transfer.reverse_bound
#print axioms Pisier.Transfer.floor_width
#print axioms Pisier.Transfer.power_size
#print axioms Pisier.Transfer.coordinate
#print axioms Pisier.Transfer.pad
#print axioms Pisier.Transfer.dimension
#print axioms Pisier.Transfer.moment_scale
#print axioms Pisier.Transfer.normalized
#print axioms Pisier.Transfer.act_entry
#print axioms Pisier.Transfer.image_dimension
#print axioms Pisier.Transfer.sublinear_embedding
