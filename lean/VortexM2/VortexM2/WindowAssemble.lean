import VortexM2.WindowCut
import VortexM2.WindowFold

open Set MeasureTheory Filter
namespace VortexM2.Window
noncomputable section
open Sector Bridge Primitive
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

def folded (F : ℝ → ℝ) (u : ℝ) :=
  (band F gap 47 u + band (fun x => F (1-x)) gap 47 u) +
  (band (fun x => F (1+x)) gap 48 u + band F 2 59 u)

theorem assembled (hi : IntervalIntegrable F volume 0 R) :
    IntervalIntegrable (folded F) volume 1 2 ∧
    (∫ u in (1:ℝ)..2, folded F u) = middle F := by
  have he : node gap 47 = 1/2 := by norm_num [node,gap]
  have hf : node gap 48 = 1 := by norm_num [node,gap]
  have ht : node 2 59 = R := by norm_num [node,R]
  have ha : gap ∈ Icc 0 R := by constructor <;> norm_num [gap,R]
  have hb : 1-gap ∈ Icc 0 R := by constructor <;> norm_num [gap,R]
  have hc : 1+gap ∈ Icc 0 R := by constructor <;> norm_num [gap,R]
  have hh : (1:ℝ)/2 ∈ Icc 0 R := by constructor <;> norm_num [R]
  have hk : (2:ℝ) ∈ Icc 0 R := by constructor <;> norm_num [R]
  have hr : R ∈ Icc 0 R := ⟨rp.le,le_rfl⟩
  have h1 := sum_rule (F:=F) (n:=47) gi (by rw [he];exact part hi ha hh)
  have h2 := sum_rule (F:=fun x => F (1-x)) (n:=47) gi (by
    rw [he]
    convert (part hi hb hh).comp_sub_left 1 using 1 <;> ring)
  have h3 := sum_rule (F:=fun x => F (1+x)) (n:=48) gi (by
    rw [hf]
    convert (part hi hc hk).comp_add_left 1 using 1 <;> ring)
  have h4 := sum_rule (F:=F) (n:=59) two_pos (by rw [ht];exact part hi hk hr)
  refine ⟨(h1.1.add h2.1).add (h3.1.add h4.1),?_⟩
  unfold folded
  rw [intervalIntegral.integral_add (h1.1.add h2.1) (h3.1.add h4.1),
    intervalIntegral.integral_add h1.1 h2.1,intervalIntegral.integral_add h3.1 h4.1,
    h1.2,h2.2,h3.2,h4.2,he,hf,ht,intervalIntegral.integral_comp_sub_left F 1,
    intervalIntegral.integral_comp_add_left F 1,show (1:ℝ)-1/2=1/2 by norm_num,
    show (1:ℝ)+1=2 by norm_num,
    intervalIntegral.integral_add_adjacent_intervals (part hi ha hh) (part hi hh hb),
    intervalIntegral.integral_add_adjacent_intervals (part hi hc hk) (part hi hk hr),middle]

end
end VortexM2.Window
