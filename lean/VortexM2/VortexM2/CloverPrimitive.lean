import VortexM2.CloverCurve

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

variable {f g p₀ q₀ : ℝ → ℂ} {f' g' p' q' : ℂ}

def form (z w u v : ℂ) := z*w*u*response z w+v
def first (z w u dz dw du : ℂ) := (2*dz*w+z*dw)*u+z*w*du
def second (z w u dz dw dv : ℂ) := z*u*(w*dz-z*dw)+dv

theorem derivative (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t)
    (hp : HasDerivAt p₀ p' t) (hq : HasDerivAt q₀ q' t)
    (hz : Allowed (f t)) (hw : g t ∈ Complex.slitPlane) :
    HasDerivAt (fun s => form (f s) (g s) (p₀ s) (q₀ s))
      (first (f t) (g t) (p₀ t) f' g' p'*response (f t) (g t)+
        second (f t) (g t) (p₀ t) f' g' q') t := by
  have hh := ((pair_derivative hf hg hz hw).mul (hg.mul hp)).add hq
  convert hh using 1
  · funext s
    rw [form]
    ring
  · have hn := Complex.slitPlane_ne_zero hw
    rw [first,second]
    field_simp
    ring

theorem transfer {p s u v : ℂ} {d : ℝ}
    (hx : ‖response Z W‖ ≤ d) (hf : ‖p-u‖ ≤ a) (hg : ‖s-v‖ ≤ b) :
    ‖p*response Z W+s-(u*response Z W+v)‖ ≤ a*d+b := by
  rw [add_sub_add_comm,← sub_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact add_le_add (mul_le_mul hf hx (norm_nonneg _) ((norm_nonneg _).trans hf)) hg

def lower (e : ℝ) (u c : ℂ) (r : ℝ) :=
  -(((1-u)/(e:ℂ))*c)*((r:ℂ)+c)

theorem form_eq (he : 0 < e) (u c : ℂ) (r : ℝ) :
    core e u c r = ((r:ℂ)+u*c)*response (chord e u c r) (chord e 1 c r)+lower e u c r := by
  have hn : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  rw [core,remainder,response,lower,phi,chord,chord,one_mul]
  field_simp
  ring

end
end VortexM2.Clover
