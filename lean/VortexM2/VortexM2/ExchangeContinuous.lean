import VortexM2.ExchangeShared

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

def profile (m : ℕ) (F P : ℝ → ℝ) (s : ℝ) :=
  ∫ t, kernel m F P (cut m) (corner m) s t ∂phaseMeasure

theorem log_max_cont (hf : Continuous F) (hr : 0 < r) :
    Continuous (fun t => Real.log (max (F t) (Clip.limit r))) :=
  (hf.max continuous_const).log fun _ =>
    ne_of_gt (lt_of_lt_of_le (by unfold Clip.limit;positivity : 0 < Clip.limit r) (le_max_right _ _))

theorem kernel_cont (m : ℕ) (hf : Continuous F) (hp : ContinuousOn P (Icc 0 Real.pi))
    (s : ℝ) :
    ContinuousOn (kernel m F P (cut m) (corner m) s) (Icc 0 Real.pi) := by
  have ha := log_max_cont (F:=fun t => kernelN t (F t)) (by unfold kernelN;fun_prop) (corner_mem m).1
  have hb := log_max_cont (F:=fun t => kernelDminus s (F s) t (F t))
    (by unfold kernelDminus;fun_prop) (cut_mem m).1
  have hc := log_max_cont (F:=fun t => kernelDplus s (F s) t (F t))
    (by unfold kernelDplus;fun_prop) (cut_mem m).1
  have hd : Continuous (logPair F (cut m) s) := hb.add hc
  have he : Continuous (front m F (cut m) (corner m) s) := by
    have hw : Continuous (Margin.w m F) := (weight_cont m).comp hf
    exact (continuous_const.mul hw).mul
      ((continuous_const.mul (continuous_const.add ha)).sub hd)
  have hh : Continuous (back m F (cut m) s) := by
    have hl : Continuous (fun t => height m (F t)) := by unfold height weight;fun_prop
    exact continuous_const.mul ((continuous_const.mul hd).sub (continuous_const.mul
      (((continuous_const.mul hf).add continuous_const).sub (hl.mul continuous_const))))
  have eq : kernel m F P (cut m) (corner m) s =
      fun t => P s*front m F (cut m) (corner m) s t+P t*back m F (cut m) s t :=
    funext (kernel_pair _ _ _ _ _ _)
  rw [eq]
  exact (continuous_const.mul he).continuousOn.add (hp.mul hh.continuousOn)

theorem solo_cont : ContinuousOn Solo.ratio (Icc 0 Real.pi) := by
  unfold Solo.ratio
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro t ht
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (Dozen.shifted ht).ne')

end
end VortexM2.Exchange
