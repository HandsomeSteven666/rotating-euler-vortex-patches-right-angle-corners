import VortexM2.Stage116
import VortexM2.AlderModels

namespace VortexM2

open Set

theorem rectangle_two {x y : ℝ} (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    let s := Alder.site x y
    |(Alder.g 2).atPoint x y-deriv initialNewtonProfile s| ≤ 1/2^78 ∧
    ‖Maple.vector 2 initialNewtonProfile s-Alder.vector 2 x y‖ ≤ 1/2^76 := by
  have hs : Alder.site x y ∈ Ioc 0 Real.pi := by
    rw [Alder.site_eq]
    exact (Mask.near (Sepal.time_domain (by decide : 9 < 10) (Alder.time_mem hx hy))).domain
  refine ⟨?_,Alder.vector_error Aspen.two.near hx hy⟩
  rw [(Aspen.two.graph.diff _ hs).deriv]
  exact Alder.slope_error Aspen.two.order hx hy

theorem rectangle_three {x y : ℝ} (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    let s := Alder.site x y
    |(Alder.g 3).atPoint x y-deriv Solo.F s| ≤ 1/2^78 ∧
    ‖Maple.vector 3 Solo.F s-Alder.vector 3 x y‖ ≤ 1/2^76 := by
  have hs : Alder.site x y ∈ Ioc 0 Real.pi := by
    rw [Alder.site_eq]
    exact (Mask.near (Sepal.time_domain (by decide : 9 < 10) (Alder.time_mem hx hy))).domain
  refine ⟨?_,Alder.vector_error Aspen.three.near hx hy⟩
  rw [(Aspen.three.graph.diff _ hs).deriv]
  exact Alder.slope_error Aspen.three.order hx hy

#check strict_ge_four
#check Alder.transport
#check Alder.drift_ok
#check Alder.diagonal_ok
#check Alder.sound
#check Alder.slope_error
#check Alder.vector_error
#check rectangle_two
#check rectangle_three
#check strict_all_of_lime
#print axioms strict_ge_four
#print axioms Alder.transport
#print axioms Alder.drift_ok
#print axioms Alder.diagonal_ok
#print axioms Alder.sound
#print axioms Alder.slope_error
#print axioms Alder.vector_error
#print axioms rectangle_two
#print axioms rectangle_three
#print axioms strict_all_of_lime

end VortexM2
