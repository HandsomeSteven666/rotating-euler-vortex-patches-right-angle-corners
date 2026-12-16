import VortexM2.PanelTraceWideEllipse

open Set MeasureTheory Filter
namespace VortexM2.Lens
noncomputable section
open Sector PanelTrace
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j i : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

/-- The annular parameter can be projected onto the unit circle first. -/
theorem radial (hr : r ∈ Icc (1/2:ℝ) 2) : |r-1|+|r⁻¹-1| ≤ 3/2 := by
  have hp : 0 < r := by linarith only [hr.1]
  have hl : 1/2 ≤ r⁻¹ := by rw [← one_div,le_div_iff₀ hp]; linarith only [hr.2]
  have hu : r⁻¹ ≤ 2 := by rw [← one_div,div_le_iff₀ hp]; linarith only [hr.1]
  rcases le_total r 1 with he|he
  · have hh : 1 ≤ r⁻¹ := by rw [← one_div,le_div_iff₀ hp,one_mul];exact he
    rw [abs_of_nonpos (sub_nonpos.mpr he),abs_of_nonneg (sub_nonneg.mpr hh)]
    linarith only [hr.1,hu]
  have hh : r⁻¹ ≤ 1 := by rw [← one_div,div_le_iff₀ hp,one_mul];exact he
  rw [abs_of_nonneg (sub_nonneg.mpr he),abs_of_nonpos (sub_nonpos.mpr hh)]
  linarith only [hr.2,hl]

theorem shadow (hW : Z ∈ unitAnnulus) :
    ∃ x ∈ Icc (-1:ℝ) 1, ‖Z+Z⁻¹-2*(x:ℂ)‖ ≤ 3/2 := by
  let r := ‖Z‖
  let W := Z/(r:ℂ)
  have hr : r ∈ Icc (1/2:ℝ) 2 := Disk.radii hW
  have hp : 0 < r := by linarith only [hr.1]
  have hn : ‖W‖ = 1 := by
    rw [show W=Z/(r:ℂ) by rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,show ‖Z‖=r by rfl,div_self hp.ne']
  have he : Z = (r:ℂ)*W := (mul_div_cancel₀ Z (by exact_mod_cast hp.ne' : (r:ℂ)≠0)).symm
  have hi : Z⁻¹ = ((r⁻¹:ℝ):ℂ)*conj W := by
    rw [he,Complex.ofReal_inv,mul_inv,Complex.inv_def W,Complex.normSq_eq_norm_sq,hn]
    norm_num
  have ha := Complex.add_conj W
  push_cast at ha
  refine ⟨W.re,abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hn),?_⟩
  rw [hi,← ha,he,show (r:ℂ)*W+((r⁻¹:ℝ):ℂ)*conj W-(W+conj W) =
      ((r-1:ℝ):ℂ)*W+((r⁻¹-1:ℝ):ℂ)*conj W by push_cast;ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_conj,hn,mul_one,mul_one,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact radial hr

theorem nearest (a : ℝ) (hh : 0 ≤ h) (hw : Z ∈ unitAnnulus) :
    ∃ L ∈ Icc a (a+h), ‖panelJoukowski (a+h/2) (h/2) Z - (L:ℂ)‖ ≤ 3/8*h := by
  obtain ⟨x,hx,he⟩ := shadow hw
  refine ⟨PanelTrace.locate a h x,locate_range hh hx,?_⟩
  rw [show panelJoukowski (a+h/2) (h/2) Z - (PanelTrace.locate a h x:ℂ) =
      ((h/4:ℝ):ℂ)*(Z+Z⁻¹-2*(x:ℂ)) by unfold panelJoukowski PanelTrace.locate;push_cast;ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ h/4)]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ h/4)).trans_eq (by ring)

end
end VortexM2.Lens
