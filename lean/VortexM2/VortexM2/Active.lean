import VortexM2.AllMGe2StrictAlignment
import VortexM2.RoundedBudgets
import VortexM2.SignedDensityBounds
import VortexM2.PackedRowSound
import VortexM2.TargetAGauss32Cell
import VortexM2.TargetBCells01
import VortexM2.TargetBCellsStdTest
import VortexM2.M2LocalClosure
import VortexM2.ContactReal
import VortexM2.M2SliceClosure

/-! Short entry point for current work. The full library also imports the original
rational quadrature benchmarks. No assertion of unconditional existence here. -/
namespace VortexM2

#check m2_right_angle_vortex_patch_exists
#check m2_right_angle_of_inputs
#check Slice.m2_strict_of_local_estimates
#print Slice.RowInputs
#print Slice.Local
#print RegularTraceInputs
#print M2AnalyticInputs
#print FiniteCert.Quadrature
#print M2Tail.Estimates
#check all_m_ge_2_strict_original_problem

#print axioms m2_prefix32_grid
#print axioms Slice.checked
#print axioms Slice.count
#print axioms Slice.cover
#print axioms Slice.m2_strict_of_local_estimates
#print axioms m2_all128_rowDefects_real
#print axioms m2_all128_rowNorms_real
#print axioms m2_all128_signedDensityS_cert
#print axioms m2_all128_signedDensityZT_cert
#print axioms m3_all128_woodbury_and_density_cert
#print axioms m4_all128_woodbury_and_density_cert
#print axioms m5_to_8_all6218_cells_coverage_cert
#print axioms m2_and_m9_to_11_certified_package
#print axioms m2_continuum_of_inputs
#print axioms m2_right_angle_of_inputs
#print axioms FiniteCert.M2.woodbury
#print axioms FiniteCert.M3.woodbury
#print axioms FiniteCert.M4.woodbury
#print axioms TracePanel.finite_bound
#print axioms M2Tail.tail_le
#print axioms Contact.cover5
#print axioms Contact.cover6
#print axioms Contact.cover7
#print axioms Contact.cover8
#print axioms m2_finite_moment_caps
#print axioms m2_rounded_row_budget
#print axioms m2_relaxed_selfmap_slack
#print axioms m3_rounded_newton_budget
#print axioms m4_rounded_newton_budget
#print axioms Packed.fast_eq_slow
#print axioms BInt.targetA_firstRegularCell_integral_enclosure
#print axioms TargetBCells01.batch_encloses
#print axioms TargetBCellsStdTest.batch_encloses
#print axioms m2_right_angle_vortex_patch_exists
#print axioms all_m_ge_2_strict_original_problem
#print axioms all_m_ge_2_strict_original_certified_package

end VortexM2
