import VortexM2.RedwoodForm

open Filter Set
namespace VortexM2.Redwood
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Frond (Pair Represents)
open Petal (sub mul bounded sub_ok mul_ok)
open Bud (scalar scalar_ok)
open Ilex (add add_ok int_ok form formula formula_ok)
open Cypress (code code_ok pair pair_ok turn turn_ok upper upper_ok first first_ok view endp
  delta delta_ok deltaCode deltaCode_ok finalLog)

def factor (m : ℕ) (x : ℝ) (y : ℝ) : ℂ :=
  1+(↑(2*x):ℂ)*I*↑(Laurel.theta m y)

def rotation (m : ℕ) (k : ℤ) : Pair :=
  ⟨scalar (2^111),(code (Laurel.column m).e).scale k⟩

theorem rotation_ok {l : ℤ} (hk : (l:ℝ) = 2*x) (m : ℕ) :
    Represents (rotation m l) (2^111) (factor m x) := by
  constructor
  · apply (scalar_ok field _).congr
    intro y
    norm_num [factor,Complex.mul_re,Complex.mul_im]
  · apply ((code_ok _).scale _).congr
    intro y
    rw [hk]
    norm_num [factor,Complex.mul_re,Complex.mul_im,Laurel.theta,Laurel.atY,Spruce.atY,
      Spruce.row,Laurel.row,Calyx.value]
    ring

theorem linear (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hx : x ∈ Ioc (0:ℝ) 96) :
    ‖Clover.direction m 0 (Laurel.phase y*x)^2-factor m x y‖ ≤ 1/2^68 := by
  let d := Laurel.phase y
  let L := (↑(2*x):ℂ)*I
  let w := L*↑(d/m:ℝ)
  have hd : late d := Sequoia.late8 hy
  have hm : 2 ≤ (m:ℝ) := by exact_mod_cast hp.order.1
  have ht : 0 < (m:ℝ) := by linarith only [hm]
  have he : Clover.direction m 0 (Laurel.phase y*x)^2 = Complex.exp w := by
    rw [Maple.zero_direction,Stem.polar_exp,sq,← Complex.exp_add]
    congr 1
    unfold w L d
    push_cast
    ring
  have hl : ‖L‖ ≤ 192 := by
    rw [show L = (↑(2*x):ℂ)*I from rfl,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by have := hx.1;positivity)]
    linarith only [hx.2]
  have hw : ‖w‖ ≤ 1/10^14 := by
    unfold w
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hd.1 ht)]
    refine (mul_le_mul_of_nonneg_right hl (div_pos hd.1 ht).le).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ ht]
    linarith only [hd.2,hm]
  have hg := (Complex.norm_exp_sub_one_sub_id_le (hw.trans (by norm_num))).trans
    (pow_le_pow_left₀ (norm_nonneg _) hw 2)
  rw [he,factor,show ∀ a b : ℂ, a-(1+b)=a-1-b by intros;ring]
  refine (norm_sub_le_norm_sub_add_norm_sub _ w _).trans ((add_le_add hg le_rfl).trans ?_)
  change _ + ‖L*↑(d/m:ℝ)-L*↑(Laurel.theta m y)‖ ≤ _
  rw [← mul_sub,norm_mul]
  exact (add_le_add le_rfl (mul_le_mul hl (Laurel.angle_ok hp hy).gap (norm_nonneg _)
    (by norm_num))).trans (by norm_num)

theorem flux (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hx : x ∈ Ioc (0:ℝ) 96)
    (hc : Willow.Close Z W a b) (he : b+1/2^68*a ≤ e) :
    ‖Ash.flux m 0 (Laurel.phase y) x Z-factor m x y*W‖ ≤ e := by
  let q := Clover.direction m 0 (Laurel.phase y*x)^2
  have hq : ‖q‖ = 1 := by unfold q;rw [norm_pow,Ash.direction_norm,one_pow]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (q*W) _).trans ?_
  change ‖q*Z-q*W‖+‖q*W-factor m x y*W‖ ≤ e
  rw [← mul_sub,← sub_mul,norm_mul,norm_mul,hq,one_mul]
  exact (add_le_add hc.gap (mul_le_mul (linear hp hy hx) hc.approx (norm_nonneg _)
    (by norm_num))).trans he

end
end VortexM2.Redwood
