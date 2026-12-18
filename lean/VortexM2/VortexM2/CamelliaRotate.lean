import VortexM2.CamelliaEdges

open Filter Set
namespace VortexM2.Camellia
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
open Bud (scalar scalar_ok)
open Cypress (code code_ok)

def factor (m : ℕ) (x y : ℝ) : ℂ :=
  let w := 2*x*Cassis.theta m y
  ⟨1-w^2/2,w-w^3/6⟩

def rotation (m : ℕ) (k : ℤ) : Pair :=
  let z := (code (Cassis.column m).e).scale k
  ⟨Block.plus field (scalar (6*2^333)) ((z.times z).scale (-(3*2^111))),
   Block.plus field (z.scale (6*2^222)) (((z.times z).times z).scale (-1))⟩

theorem theta_ok (m : ℕ) :
    Exact field (code (Cassis.column m).e) (fun y => 2^111*Cassis.theta m y) := by
  apply (code_ok _).congr
  intro y
  rw [Cassis.theta,Laurel.atY,Spruce.atY,Spruce.row,Laurel.row,Calyx.value,Calyx.value]
  ring

theorem rotation_ok {l : ℤ} (hk : (l:ℝ) = 2*x) (m : ℕ) :
    Represents (rotation m l) (6*2^333) (factor m x) := by
  have hw := (theta_ok m).scale l
  constructor
  · apply ((scalar_ok field _).plus ((hw.times hw).scale _)).congr
    intro y
    norm_num [factor,hk]
    ring
  · apply ((hw.scale _).plus (((hw.times hw).times hw).scale _)).congr
    intro y
    norm_num [factor,hk]
    ring

theorem cubic (ht : |t| ≤ 2/10^6) :
    ‖polarUnit t-(⟨1-t^2/2,t-t^3/6⟩:ℂ)‖ ≤ 1/10^23 := by
  have hw : ‖(t:ℂ)*I‖ ≤ 2/10^6 := by
    rwa [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have he : (∑ k ∈ Finset.range 4, ((t:ℂ)*I)^k/(k.factorial:ℂ)) =
      (⟨1-t^2/2,t-t^3/6⟩:ℂ) := by
    apply Complex.ext <;>
      norm_num [Finset.sum_range_succ,Nat.factorial,pow_succ,Complex.mul_re,Complex.mul_im,
        Complex.div_ofNat_re,Complex.div_ofNat_im] <;> ring
  rw [Stem.polar_exp,← he]
  refine (Complex.exp_bound (hw.trans (by norm_num)) (by decide : 0 < 4)).trans ?_
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hw _) (by positivity)).trans
    (by norm_num [Nat.factorial])

theorem precise (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    |Cassis.theta m y| ≤ 1/10^8 := by
  have ha := ((Cassis.small hy).ratio hp.order.1)
  have hv := (Cassis.angle_ok hp hy).gap
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le] at hv
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hv.1,hv.2]

theorem rotate (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hx : x ∈ Ioc (0:ℝ) 96) :
    ‖Clover.direction m 0 (Cassis.phase y*x)^2-factor m x y‖ ≤ 1/2^68 := by
  have he : Clover.direction m 0 (Cassis.phase y*x)^2 =
      polarUnit (2*x*(Cassis.phase y/m)) := by
    rw [Maple.zero_direction,Stem.polar_exp,Stem.polar_exp,sq,← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hx' : |2*x| ≤ 192 := by rw [abs_le];constructor <;> linarith only [hx.1,hx.2]
  have ht : |2*x*Cassis.theta m y| ≤ 2/10^6 := by
    rw [abs_mul]
    exact (mul_le_mul hx' (precise hp hy) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h := (Cassis.angle_ok hp hy).gap
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h
  rw [he]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (Stem.polar_lip _ _) (cubic ht)).trans ?_)
  rw [← mul_sub,abs_mul]
  exact (add_le_add (mul_le_mul hx' h (abs_nonneg _) (by norm_num)) le_rfl).trans (by norm_num)

theorem flux (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hx : x ∈ Ioc (0:ℝ) 96)
    (hc : Willow.Close Z W a b) (he : b+1/2^68*a ≤ e) :
    ‖Ash.flux m 0 (Cassis.phase y) x Z-factor m x y*W‖ ≤ e := by
  let q := Clover.direction m 0 (Cassis.phase y*x)^2
  have hq : ‖q‖ = 1 := by unfold q;rw [norm_pow,Ash.direction_norm,one_pow]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (q*W) _).trans ?_
  change ‖q*Z-q*W‖+‖q*W-factor m x y*W‖ ≤ e
  rw [← mul_sub,← sub_mul,norm_mul,norm_mul,hq,one_mul]
  exact (add_le_add hc.gap (mul_le_mul (rotate hp hy hx) hc.approx (norm_nonneg _)
    (by norm_num))).trans he

end
end VortexM2.Camellia
