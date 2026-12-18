import VortexM2.AshCertify

open Filter Set
namespace VortexM2.Ash
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord lead vertex Witness Packet)
open Complex (I)
open Maple (scale)
open Lens (root)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {w v : Witness} {ε δ : ℝ}

def weight (m k : ℕ) (F : ℝ → ℝ) (d x : ℝ) (p : Bool) :=
  let B := major m k F d x
  (B+(scale k (d/m):ℂ)*shift m F d p)*B

def flux (m k : ℕ) (d x : ℝ) (C : ℂ) := Clover.direction m k (d*x)^2*C

theorem jump_eq (m k : ℕ) (F : ℝ → ℝ) (d x : ℝ) (p : Bool) (D C H J : ℂ) :
    endValue m k F d x p D C-endValue m k F d x p H J =
      endValue m k F d x p (D-H) (C-J) := by
  simp only [endValue]
  ring

theorem jump_error (hg : Maple.Graph m P F M) (hd : d ∈ Ioc 0 Real.pi)
    (hx : x ∈ Icc Clover.floor (Clover.ceiling d)) (k : ℕ) (p : Bool) (D C : ℂ)
    (he : ‖weight m k F d x p*D‖ ≤ ε) :
    ‖endValue m k F d x p D C-flux m k d x C‖ ≤ ε*2^15 := by
  have hh := (Clover.admissible hg.order hg.frame hd hx k p).2.2
  change ‖Clover.direction m k (d*x)^2*(weight m k F d x p*D*response m k F d x p+C)-
    Clover.direction m k (d*x)^2*C‖ ≤ _
  rw [← mul_sub,add_sub_cancel_right,norm_mul,norm_pow,direction_norm,one_pow,one_mul,norm_mul,
    response,norm_div,direction_norm,div_one]
  exact mul_le_mul he hh (norm_nonneg _) ((norm_nonneg _).trans he)

def cost (m k : ℕ) (F : ℝ → ℝ) (d x : ℝ) (p : Bool) (w v : Witness) :=
  ‖weight m k F d x p*(w.p x-v.p x)‖

def traceAt (m k : ℕ) (F : ℝ → ℝ) (d x : ℝ) (p : Bool) (w : Witness) :=
  (Maple.rescale (scale k (d/m)) (rotate m k d w)).value m k F d (vertex m F d p) x

theorem jump (hg : Maple.Graph m P F M) (hd : d ∈ Ioc 0 Real.pi)
    (hx : x ∈ Icc Clover.floor (Clover.ceiling d)) (k : ℕ) (p : Bool)
    (he : cost m k F d x p w v ≤ ε) :
    ‖traceAt m k F d x p w-traceAt m k F d x p v-flux m k d x (w.q x-v.q x)‖ ≤ ε*2^15 := by
  have hp := Clover.floor_pos.trans_le hx.1
  rw [traceAt,traceAt,end_eq hg.order hd.1 hp,end_eq hg.order hd.1 hp,jump_eq]
  exact jump_error hg hd hx k p _ _ he

end
end VortexM2.Ash
