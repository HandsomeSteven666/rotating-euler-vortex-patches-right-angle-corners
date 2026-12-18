import VortexM2.AraliaMotion
import VortexM2.CamelliaRotate

open Filter Set
namespace VortexM2.Aralia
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

open Acacia (Pair atY row)
open Tamarix (column theta)
open Sorbus (site)
variable {v : Pair} {l₀ : ℤ} {w u : ℕ}

theorem anchor_angle (hp : Profile m F M) :
    |theta m 1| ≤ 1/10^8 := by
  have ha := (Acer.small (show 20 ≤ (20:ℝ) by norm_num)).ratio hp.order.1
  have hv := precise hp (show 1 ∈ Icc (-1:ℝ) 1 by norm_num)
  have he : site 1 = Limit.angle 20 := by
    rw [Sorbus.site_eq,Grove.angle,Limit.angle]
    norm_num
  rw [he,abs_le] at hv
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hv.1,hv.2]

theorem initial (hp : Profile m F M) (hl : |(l₀:ℝ)| ≤ 192) (hc : validRot m l₀ v = true) :
    ‖v.val 1-raw m l₀ 1‖ ≤ 1/2^73 := by
  simp only [validRot,Bool.and_eq_true] at hc
  have ht : |(l₀:ℝ)*theta m 1| ≤ 2/10^6 := by
    rw [abs_mul]
    exact (mul_le_mul hl (anchor_angle hp) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hh := Camellia.cubic ht
  rw [norm_sub_rev] at hh
  have he := Stem.polar_lip ((l₀:ℝ)*theta m 1) (value m l₀ 1)
  rw [value,← mul_sub,abs_mul,abs_sub_comm] at he
  have hu := he.trans (mul_le_mul hl (precise hp (by norm_num)) (abs_nonneg _) (by norm_num))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (anchor_ok hc.1.2) ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add hh hu))).trans (by norm_num))

theorem move (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (hl : |(l₀:ℝ)| ≤ 192) (hc : validRot m l₀ v = true) :
    ‖v.val y-raw m l₀ y‖ ≤ 1/2^68 := by
  have hd (s : ℝ) (_ : s ∈ Icc (-1:ℝ) 1) :=
    (norm_deriv m l₀ v s).hasDerivWithinAt (s:=Icc (-1:ℝ) 1)
  have hb (s : ℝ) (hs : s ∈ Icc (-1:ℝ) 1) := tangent_bound hp hs hl hc
  have hx := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (show 1 ∈ Icc (-1:ℝ) 1 by norm_num) hy
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hy.2)] at hx
  have hh := initial hp hl hc
  rw [undo_eq] at hh ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hx hh).trans (by linarith only [hy.1]))

def factor (m : ℕ) (p : Bool) (y : ℝ) := (unit m p).val y

theorem rotate (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) {p : Bool} (hx : (freq p:ℝ) = 2*x) :
    ‖Clover.direction m 0 (site y*x)^2-factor m p y‖ ≤ 1/2^68 := by
  have he : Clover.direction m 0 (site y*x)^2 = raw m (freq p) y := by
    rw [Maple.zero_direction,raw,value,hx,Stem.polar_exp,Stem.polar_exp,sq,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he,norm_sub_rev]
  exact move hp hy (by cases p <;> norm_num [freq]) (rot_pass hp.order p)

theorem flux (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) {p : Bool} (hx : (freq p:ℝ) = 2*x)
    (hc : Willow.Close Z W a b) (he : b+1/2^68*a ≤ e) :
    ‖Ash.flux m 0 (site y) x Z-factor m p y*W‖ ≤ e := by
  let q := Clover.direction m 0 (site y*x)^2
  have hq : ‖q‖ = 1 := by unfold q;rw [norm_pow,Ash.direction_norm,one_pow]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (q*W) _).trans ?_
  change ‖q*Z-q*W‖+‖q*W-factor m p y*W‖ ≤ e
  rw [← mul_sub,← sub_mul,norm_mul,norm_mul,hq,one_mul]
  exact (add_le_add hc.gap (mul_le_mul (rotate hp hy hx) hc.approx (norm_nonneg _)
    (by norm_num))).trans he

end
end VortexM2.Aralia
