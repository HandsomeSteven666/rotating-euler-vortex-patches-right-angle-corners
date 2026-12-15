import VortexM2.FoldSizes
import VortexM2.FoldBlend

open Set MeasureTheory Filter
namespace VortexM2.Fold
noncomputable section
open Clip
variable {d s t y z x δ r a b : ℝ} {F P C : ℝ → ℝ} {m i j : ℕ}

open Scalar

def q2 (i : Dozen.Id) := approx 2 old (Dozen.ratio i) (1/20000)
def q3 := approx 3 Solo.F Solo.ratio (1/2000)
def mix2 (d s : ℝ) := ∑ i : Dozen.Id, Dozen.hat i d * q2 i s
def mix3 (d s : ℝ) := Solo.u d * q3 s

theorem gap2 (hf : Ridge.Data old) (h : Margin.Floor2) (i : Dozen.Id) :
    Gap (Dozen.q i) (q2 i) (1/100) := by
  have hg := common Dozen.correction Dozen.ratio (Margin.regular2 h) hf old_valid
    (fun _ _ => rfl) (fun i _ hs => Dozen.scale_int i hs) (Margin.eval_two h) i
    (size2 i) (by norm_num : (0:ℝ) < 1/20000)
  exact hg.le (by norm_num)

theorem gap3 (hf : Ridge.Data Solo.F) (e : Margin.Est) :
    Gap Solo.q q3 (1/100) := by
  have hr := physical_int (m := 3) (by decide) hf.meas Solo.cap_F
  have he : ∀ f x, (Margin.T3' e f).1 x = pair (Solo.R x) f := fun f x => physical_row 3 Solo.F x f
  have hg := common Solo.correction (fun _ => Solo.ratio) (Margin.regular3 e) hf hr
    (fun _ _ => rfl) (fun _ _ hs => Solo.scale_int hs) he 0 size3 (by norm_num : (0:ℝ)<1/2000)
  exact hg.le (by norm_num)

theorem combined2 (hf : Ridge.Data old) (h : Margin.Floor2) (d : ℝ) :
    Gap (Dozen.blend d) (mix2 d) (1/100) :=
  combine (gap2 hf h) (fun i => Dozen.hat_pos i d) (Dozen.hat_sum d) (by norm_num)

theorem combined3 (hf : Ridge.Data Solo.F) (e : Margin.Est) (hd : 0 < d) :
    Gap (single d) (mix3 d) (1/100) := by
  have hu : Solo.u d ∈ Icc 0 1 := by
    unfold Solo.u
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  exact (gap3 hf e).scale hu

end
end VortexM2.Fold
