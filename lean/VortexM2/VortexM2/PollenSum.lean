import VortexM2.PollenMerge

open Filter Set
namespace VortexM2.Pollen
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Bud (angle approx)
open BoundaryLog (unitStep width target)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Grove (scaled seq vec far)
variable {v : ℕ → ℝ}

def start (m : ℕ) (z : ℂ) (f : ℝ) := -(576/(m:ℝ))*power z 0*f

def subtotal (m : ℕ) (z : ℂ) (h : ℝ) (v : ℕ → ℝ) (n : ℕ) :=
  start m z (Sap.zero m h) + ∑ j ∈ Finset.range n, weight z (width m h) j*v j

theorem combine (z : ℂ) (m n : ℕ) (h : ℝ) :
    center z (width m h) n + 1152/m*(Grove.coeff (-z) (n+1)).re*h =
      weight z (width m h) n := by
  rw [← merge,monomial_re,width,Nat.cast_succ,show (n:ℝ)+1+2=n+3 by ring]
  ring

set_option maxHeartbeats 800000 in
theorem partial_sum (hu : u = 1+(width m h:ℂ)*z) (v : ℕ → ℝ) (n : ℕ) :
    scaled m (-z) u (seq m h v) v (n+1) = subtotal m z h v n +
      center z (width m h) n*v n + incoming z (width m h) (n+1)*v (n+1) := by
  induction n with
  | zero =>
    rw [scaled,scaled,first_term hu,next_term hu,monomial_re,Grove.seq,subtotal,Finset.range_zero,
      Finset.sum_empty,start,center,Nat.cast_zero]
    ring
  | succ n ih =>
    rw [scaled,ih,next_term hu,Grove.seq,subtotal,subtotal,Finset.sum_range_succ,← combine z m n h,
      monomial_re]
    unfold center
    ring

def sum (m : ℕ) (z : ℂ) (g f : ℝ) (v : ℕ → ℝ) :=
  start m z f + ∑ j ∈ Finset.range 10, weight z g j*v j

theorem collected (hu : u = 1+(width m h:ℂ)*z) (k : ℕ) (t : ℝ) :
    far m k t h (-z) u = sum m z (width m h) (Sap.zero m h) (vec m k t) := by
  rw [far,partial_sum hu _ 10,show vec m k t 10 = 0 from if_neg (by decide),
    show vec m k t (10+1) = 0 from if_neg (by decide),mul_zero,mul_zero,add_zero,add_zero]
  rfl

theorem collected_real (hm : m ∈ Icc 2 3) (F : ℝ → ℝ) (L : ℝ) (k : ℕ) :
    far m k (Grove.span L) (96*Limit.angle L) (Grove.motion m F L) (Grove.point m F L) =
      sum m (-Grove.motion m F L) (width m (96*Limit.angle L)) (Sap.zero m (96*Limit.angle L))
        (vec m k (Grove.span L)) := by
  simpa only [neg_neg] using collected (rebuild hm F L) k (Grove.span L)

end
end VortexM2.Pollen
