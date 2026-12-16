import VortexM2.PanelTraceUnfold

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

theorem chop {f : ℝ → ℝ} (hi : IntervalIntegrable f volume 0 b) (ha : a ∈ Icc 0 b) :
    (∫ s in (0:ℝ)..b, f s) = (∫ s in (0:ℝ)..a, f s) + ∫ s in a..b, f s := by
  have hl : IntervalIntegrable f volume 0 a := by
    apply hi.mono_set
    rw [uIcc_of_le ha.1,uIcc_of_le (ha.1.trans ha.2)]
    exact Icc_subset_Icc le_rfl ha.2
  exact (intervalIntegral.integral_add_adjacent_intervals hl (hl.symm.trans hi)).symm

def cycle (m : ℕ) (F : ℝ → ℝ) (d t : ℝ) :=
  ∫ s in (0:ℝ)..2*Real.pi, row m (evenProfile F) (-d) t s

theorem cycle_eq (hm : 1 ≤ m) (hf : Bridge.Frame P F y) (ht : 0 ≤ t) (d : ℝ) :
    cycle m F d t = (∫ s, row m F (-d) t s ∂phaseMeasure) +
      ∫ s, row m F d t s ∂phaseMeasure := by
  have hp : Real.pi ≤ 2*Real.pi := by linarith only [Real.pi_pos]
  rw [cycle,chop (full_int hm hf ht d) ⟨Real.pi_pos.le,hp⟩,phaseMeasure,
    ← intervalIntegral.integral_of_le Real.pi_pos.le,← intervalIntegral.integral_of_le Real.pi_pos.le]
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le Real.pi_pos.le]
    exact fun _ hs => row_left _ _ _ _ hs.2
  have hx := intervalIntegral.integral_comp_sub_left
    (a:=Real.pi) (b:=2*Real.pi) (row m F d t) (2*Real.pi)
  rw [sub_self,show 2*Real.pi-Real.pi=Real.pi by ring] at hx
  rw [← hx]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hp]
  exact fun _ hs => row_right hm _ _ _ hs.1

theorem stretch (f : ℝ → ℝ) (a b : ℝ) :
    (∫ s in a..b, f s) = (b-a)*(∫ x in (0:ℝ)..1, f ((b-a)*x+a)) := by
  have he := intervalIntegral.smul_integral_comp_mul_add (a:=(0:ℝ)) (b:=1) f (b-a) a
  rw [smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel] at he
  exact he.symm

def arm (m : ℕ) (F : ℝ → ℝ) (d t a : ℝ) :=
  ∫ x in (0:ℝ)..1, row m (evenProfile F) (-d) t ((d-a)*x+a)

theorem cycle_split (hm : 1 ≤ m) (hf : Bridge.Frame P F y) (ht : 0 ≤ t)
    (hd : d ∈ Ioc 0 Real.pi) :
    cycle m F d t = d*arm m F d t 0 + (2*Real.pi-d)*arm m F d t (2*Real.pi) := by
  have ha : d ∈ Icc 0 (2*Real.pi) := ⟨hd.1.le,by linarith only [hd.2,Real.pi_pos]⟩
  rw [cycle,chop (full_int hm hf ht d) ha,
    intervalIntegral.integral_symm (b:=d) (a:=2*Real.pi),
    stretch _ 0 d,stretch _ (2*Real.pi) d,sub_zero,← neg_mul,neg_sub,arm,arm,sub_zero]

end
end VortexM2.PanelTrace
