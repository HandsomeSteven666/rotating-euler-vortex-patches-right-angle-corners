import VortexM2.PanelTraceDrive

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

def response (A : Wall.Poly) (Z : ℂ) := Disk.q A Z + Z^2*deriv (Disk.q A) Z

theorem response_bound (ht : Atlas.test A = true) (hb : bends A = true)
    (hx : x ∈ Icc (0:ℝ) 1) (hz : ‖Z-x‖ ≤ 1/192) :
    ‖response A Z‖ ≤ 51/10 ∧ |(response A Z).im| ≤ 9/25 := by
  obtain ⟨hu,hv⟩ := Atlas.control ht _ hx _ (by linarith only [hz] : ‖Z-x‖ ≤ 1/96)
  obtain ⟨hl,hd⟩ := q_variation ht hb hx hz
  have hx1 : ‖(x:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1];exact hx.2
  have hz1 : ‖Z‖ ≤ 101/100 := by
    have he := norm_sub_le_norm_sub_add_norm_sub Z x 0
    rw [sub_zero,sub_zero] at he
    linarith only [he,hx1,hz]
  have he : ‖Z^2-(x:ℂ)^2‖ ≤ 201/100*(1/192) := by
    rw [sq_sub_sq,norm_mul]
    have hh := (norm_add_le Z (x:ℂ)).trans (add_le_add hz1 hx1)
    exact mul_le_mul (hh.trans_eq (by norm_num)) hz (norm_nonneg _) (by norm_num)
  have hr : (response A x).im = 0 := by
    simp [response,Disk.q_real,← Complex.ofReal_pow,Complex.mul_im,q_step_real]
  constructor
  · refine (norm_add_le _ _).trans ((add_le_add hu (show ‖Z^2*deriv (Disk.q A) Z‖ ≤ (101/100)^2*3 from ?_)).trans ?_)
    · rw [norm_mul,norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz1 2) hl (norm_nonneg _) (by positivity)
    norm_num
  have hi := Complex.abs_im_le_norm (response A Z-response A x)
  rw [Complex.sub_im,hr,sub_zero] at hi
  refine hi.trans ?_
  unfold response
  rw [add_sub_add_comm,show Z^2*deriv (Disk.q A) Z-(x:ℂ)^2*deriv (Disk.q A) x =
    (Z^2-(x:ℂ)^2)*deriv (Disk.q A) Z +
      (x:ℂ)^2*(deriv (Disk.q A) Z-deriv (Disk.q A) x) by ring]
  have h1 : ‖(Z^2-(x:ℂ)^2)*deriv (Disk.q A) Z‖ ≤ 201/100*(1/192)*3 := by
    rw [norm_mul]
    exact mul_le_mul he hl (norm_nonneg _) (by norm_num)
  have h2 : ‖(x:ℂ)^2*(deriv (Disk.q A) Z-deriv (Disk.q A) x)‖ ≤ 56*‖Z-x‖ := by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx1)).trans hd
  refine (norm_add_le _ _).trans ((add_le_add hv ((norm_add_le _ _).trans (add_le_add h1 h2))).trans ?_)
  linarith only [hz]

end
end VortexM2.PanelTrace
