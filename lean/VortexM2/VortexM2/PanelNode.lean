import VortexM2.PanelCheck
import VortexM2.CapFamily

open Set MeasureTheory
namespace VortexM2.Panels
open Sector Barrier
noncomputable section
variable {m : ℕ} {M A x y u v : ℝ}
variable {r a : ℚ} {p : Node}

theorem Nz (x : ℝ) : kernelN 0 x = (Real.exp x-1)^2/(Real.exp x*2) := by
  rw [kernelN,Real.cos_zero,Real.cosh_eq,Real.exp_neg]
  field_simp
  ring

def ratio (M x : ℝ) := (1+Real.exp x)*(Real.exp (M-x)/(Real.exp (M-x)-1))

theorem rp (hx : x < M) : 0 < ratio M x := by
  have := sub_pos.mpr (Real.one_lt_exp_iff.mpr (sub_pos.mpr hx))
  unfold ratio
  positivity

theorem logs (hx : x < M) (A : ℝ) :
    B A M x = 2*Real.log (ratio M x) - 2*A*(Real.exp x/(1+Real.exp x)) := by
  have h := sub_pos.mpr (Real.one_lt_exp_iff.mpr (sub_pos.mpr hx))
  rw [B,log_form,Nz,Real.log_div (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (Real.exp_pos _).ne' (by norm_num : (2:ℝ) ≠ 0),Real.log_exp,U_form,ratio,
    Real.log_mul (by positivity) (by positivity),Real.log_div (Real.exp_pos _).ne' h.ne',
    Real.log_exp,show 1-1/(1+Real.exp x) = Real.exp x/(1+Real.exp x) by field_simp]
  push_cast
  ring

theorem vtx {l h z b c : ℝ} (hx : x < M) (hl : 0 ≤ l) (hz : 1 < z)
    (he : l ≤ Real.exp x) (he' : Real.exp x ≤ h) (hu : z ≤ Real.exp (M-x))
    (ha : 0 ≤ A) (hA : A ≤ b)
    (hc : (1+h)*z ≤ Real.exp (c/2+A*(l/(1+l)))*(z-1)) : B b M x ≤ c := by
  have hr : ratio M x ≤ Real.exp (c/2+A*(l/(1+l))) := by
    unfold ratio
    refine le_trans ?_ (show (1+h)*(z/(z-1)) ≤ _ by
      rw [← mul_div_assoc]; exact (div_le_iff₀ (by linarith)).mpr hc)
    have hv : 0 < Real.exp (M-x)-1 := by linarith
    apply mul_le_mul (add_le_add_left he' _) _ (by positivity) (by linarith [Real.exp_pos x])
    rw [div_le_div_iff₀ hv (by linarith : 0 < z-1)]
    linarith
  have hp : l/(1+l) ≤ Real.exp x/(1+Real.exp x) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [logs hx]
  linarith only [(Real.log_le_iff_le_exp (rp hx)).mpr hr,
    mul_le_mul hA hp (by positivity) (ha.trans hA)]

theorem vertex_ok (A : ℝ) (ha : 0 ≤ a) (hA : (a:ℝ) ≤ A) (h : vertex r a p = true) :
    (p.x:ℝ) ∈ Ico 0 (r:ℝ) ∧ B A r p.x ≤ p.c := by
  simp only [vertex,decide_eq_true_eq] at h
  obtain ⟨hx,hr,hrN,hb,hb',hl,hz,he⟩ := h
  have hh := sound hx (hr.trans hrN)
  have hv := sound (sub_nonneg.mpr hr.le) (show r-p.x < N by linarith)
  have hq := sound hb hb'
  have he' : (1+(hi p.x:ℝ))*(lo (r-p.x):ℝ) ≤
      (lo (angle a p):ℝ)*((lo (r-p.x):ℝ)-1) := by exact_mod_cast he
  have hzr : 1 < (lo (r-p.x):ℝ) := by exact_mod_cast hz
  have hr' : (p.x:ℝ) < (r:ℝ) := by exact_mod_cast hr
  rw [Rat.cast_sub] at hv
  refine ⟨⟨by exact_mod_cast hx,hr'⟩,vtx hr' (by exact_mod_cast hl) hzr hh.1 hh.2 hv.1
    (by exact_mod_cast ha) hA ?_⟩
  have hh' := he'.trans (mul_le_mul_of_nonneg_right hq.1 (sub_nonneg.mpr hzr.le))
  unfold angle at hh'
  push_cast at hh'
  exact hh'
#print axioms vertex_ok

end
end VortexM2.Panels
