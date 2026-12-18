import VortexM2.SepalShift

open Filter Set
namespace VortexM2.Sepal
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Bridge (Frame)
open Frond (data)

theorem small_bound {w : ℕ} (he : small w = true) (hx : x ∈ Icc (-1:ℝ) 1) :
    |Frond.approx w x| ≤ 1/2 := by
  rw [small,decide_eq_true_eq] at he
  have hh : (Density.mass (lift w):ℝ) ≤ 2^85 := by exact_mod_cast he
  rw [Frond.approx,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2^86)]
  linarith only [bound (lift w) 0 hx,hh]

theorem pole_bound (hm : m ∈ Icc 2 3) (hi : i < 10) (hj : j < m)
    (ht : t ∈ Icc (knot i) (knot (i+1))) :
    ‖Frond.pole (data m i) j (position i t)‖ ≤ 1 := by
  have hu : m ∈ [2,3] := by obtain ⟨_,_⟩ := hm;simp;omega
  have hh := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp poles_all
    m hu) i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  rw [poleCheck,Bool.and_eq_true] at hh
  have hx := Frond.position_mem ht
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (small_bound hh.1 hx) (small_bound hh.2 hx)).trans (by norm_num))

theorem replace_s (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |frequency i t-Mask.angle t| ≤ 1/2^100 := by
  have he := Mask.near (time_domain hi ht)
  have hp := abs_le.mp (Stem.frequency_bound hi ht)
  rw [abs_le]
  constructor <;> linarith only [hp.1,hp.2,he.gap,he.le,he.domain.2,Real.pi_lt_four]

def base (i : ℕ) (t : ℝ) := 1-frequency i t/(2*factor)

theorem base_close (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |base i t-(1-Mask.angle t/(2*Real.pi))| ≤ 1/2^99 := by
  have hp : |factor-Real.pi| ≤ 1/2^120 := Stem.link_pi
  have hh : 3 ≤ factor := by linarith only [(abs_le.mp hp).1,Real.pi_gt_d2]
  have hs := Mask.near (time_domain hi ht)
  have hf := Real.pi_pos
  have hu : 0 < factor := by linarith only [hh]
  have h1 : |Mask.angle t| ≤ 4 := by
    rw [abs_of_pos hs.pos]
    exact hs.le.trans (hs.domain.2.trans Real.pi_lt_four.le)
  rw [base,sub_sub_sub_cancel_left,show Mask.angle t/(2*Real.pi)-frequency i t/(2*factor) =
    ((factor-Real.pi)*Mask.angle t-Real.pi*(frequency i t-Mask.angle t))/(2*Real.pi*factor)
    by field_simp;ring,abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi*factor),
    div_le_iff₀ (by positivity)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hf]
  have h2 := mul_le_mul hp h1 (abs_nonneg _) (by norm_num)
  have h3 := mul_le_mul Real.pi_lt_four.le (replace_s hi ht) (abs_nonneg _) (by norm_num)
  linarith only [h2,h3,mul_le_mul Real.pi_gt_three.le hh (by norm_num) hf.le]

def height (P : ℝ → ℝ) (i : ℕ) (t : ℝ) := base i t*mellinQ P (zeta i t)

theorem height_error (ha : Atlas.test A = true) (hg : Frame (Hol.source A) F M)
    (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |height (Hol.source A) i t-F (Mask.angle t)/Mask.angle t| ≤ 1/2^82 := by
  have he := Mask.near (time_domain hi ht)
  have hs : Mask.angle t ∈ Ioc 0 Real.pi := ⟨he.pos,he.le.trans he.domain.2⟩
  have hb : |1-Mask.angle t/(2*Real.pi)| ≤ 1 := by
    have hp : Mask.angle t/(2*Real.pi) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith only [hs.2,Real.pi_pos])
    rw [abs_of_nonneg (sub_nonneg.mpr hp)]
    exact sub_le_self _ (div_nonneg hs.1.le (by positivity))
  rw [height,hg.graph _ hs,centerA,mul_assoc,mul_div_cancel_left₀ _ hs.1.ne',
    show ∀ b c x y : ℝ, b*x-c*y = (b-c)*x+c*(x-y) by intros;ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (base_close hi ht) (hg.q (zeta_mem hi ht))
    (abs_nonneg _) (by norm_num)) (mul_le_mul hb (q_close ha hi ht) (abs_nonneg _)
    zero_le_one)).trans (by norm_num)

end
end VortexM2.Sepal
