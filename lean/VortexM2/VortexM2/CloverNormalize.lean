import VortexM2.OrchidModels

open Filter Set
namespace VortexM2.Clover
noncomputable section
open Sector
open BoundaryLog
open Primitive (rad)
open Graded (place table)
open Complex (log)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def chord (e : ℝ) (u c : ℂ) (r : ℝ) := ((r:ℂ)-u*c)/(e:ℂ)
def phi (z : ℂ) := z*log z
def remainder (Z Q : ℂ) := phi Z-Z*log Q-(Z-Q)

def core (e : ℝ) (u c : ℂ) (r : ℝ) :=
  ((r:ℂ)+u*c)*remainder (chord e u c r) (chord e 1 c r) -
    (e:ℂ)*(((1-u)/(e:ℂ))*c)^2

theorem normalize_log (he : 0 < e) (hz : Z ≠ 0) :
    log Z = (Real.log e:ℂ)+log (Z/(e:ℂ)) := by
  have hn : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hl := Complex.log_ofReal_mul he (div_ne_zero hz hn)
  rw [mul_div_cancel₀ _ hn] at hl
  exact hl

theorem log_sub (he : 0 < e) (hq : W ≠ 0) (Z : ℂ) :
    Z*(log Z-log W) = (e:ℂ)*(phi (Z/(e:ℂ))-(Z/(e:ℂ))*log (W/(e:ℂ))) := by
  by_cases hz : Z = 0
  · simp [hz,phi]
  have hn : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  rw [normalize_log he hz,normalize_log he hq,add_sub_add_left_eq_sub,phi,← mul_sub,
    ← mul_assoc,mul_div_cancel₀ _ hn]

theorem normalized (he : 0 < e) (hc : (r:ℂ)-z ≠ 0) (u : ℂ) :
    piece u z r = (e:ℂ)*core e u z r := by
  have hn : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  rw [piece,delta,sq_sub_sq,mul_assoc,log_sub he hc,core,remainder,chord,chord,one_mul]
  field_simp
  ring

def combined (e : ℝ) (u c : ℂ) (r : ℝ) :=
  (core e u c r+core e (conj u) c r).re

theorem near_eq (he : 0 < e) (hc : (r:ℂ)-z ≠ 0) (u : ℂ) :
    nearPair u z r = e*combined e u z r := by
  rw [nearPair,normalized he hc,normalized he hc,← mul_add,Complex.re_ofReal_mul,combined]

theorem boundary (hm : 2 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (k : ℕ) (F : ℝ → ℝ) :
    (rad m (F s):ℂ)-polarUnit (Orbit.angle m k s) ≠ 0 := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hp := hs.1
  exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity : 0 < s/(4*m))
    (separation (by omega) hs k (show 0 ≤ rad m (F s) from (Real.exp_pos _).le)))

end
end VortexM2.Clover
