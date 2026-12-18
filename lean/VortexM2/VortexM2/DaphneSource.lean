import VortexM2.DaphneInput

open Filter Set
namespace VortexM2.Daphne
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
open Petal (sub sub_ok mul mul_ok bounded entries)
open Ilex (add add_ok int_ok number number_ok repack)
open Buxus (input index eAt speedAt point ratio v pointCode ratioCode)
open Laburnum (tableAt atX liftP)
open Cassis (Vector)
open Density (mass)
open Bud (scalar scalar_ok)
open Calyx (image)
variable {u₀ w₀ : ℕ} {p : Bool} {c : Vector} {w : List Vector}

def source (m j : ℕ) (p : Bool) (n : ℕ) : ℕ :=
  if p && n != 0 then (Genista.entry m (index j) (n-1)).r else (tableAt m (index j) n).r
def sign (m : ℕ) (p : Bool) (n : ℕ) : ℤ :=
  if p && n == 0 && m != 2 then -1 else 1
def coeff (m j : ℕ) (p : Bool) (n : ℕ) (z : ℝ) : ℂ :=
  (sign m p n:ℂ)*(atX (source m j p n) z:ℂ)
def basis (m j : ℕ) (p : Bool) (n : ℕ) : Pair :=
  mul ⟨raw (source m j p n),scalar 0⟩ (sign m p n)

theorem basis_ok (m j : ℕ) (p : Bool) (n : ℕ) :
    Represents (basis m j p n) (2^101) (coeff m j p n) := by
  have h (w : ℕ) : Represents ⟨raw w,scalar 0⟩ (2^101) (fun z => (atX w z:ℂ)) :=
    ⟨exact_raw w,(scalar_ok _ _).congr fun _ => by simp⟩
  exact int_ok (h _) _

theorem norm_input (u : ℕ) (hy : y ∈ Icc (-1:ℝ) 1) :
    |atX u y| ≤ (mass (entries u):ℝ)/2^100 := by
  rw [atX,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2^100)]
  exact div_le_div_of_nonneg_right (Hemlock.sum_bound hy _ _) (by positivity)

def light (m j : ℕ) (p : Bool) (n : ℕ) :=
  decide (mass (entries (source m j p n)) ≤ 3*2^100)
def size (u : Vector) := decide (mass (entries u.r)+mass (entries u.i) ≤ 4*2^100)

theorem coeff_bound (hy : y ∈ Icc (-1:ℝ) 1) (hl : light m j p n = true) :
    ‖coeff m j p n y‖ ≤ 3 := by
  rw [light,decide_eq_true_eq] at hl
  have ha : (mass (entries (source m j p n)):ℝ) ≤ 3*2^100 := by exact_mod_cast hl
  rw [coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    show ‖(sign m p n:ℂ)‖ = 1 by unfold sign;split <;> simp,one_mul]
  linarith only [norm_input (source m j p n) hy,ha]

theorem size_ok (hy : y ∈ Icc (-1:ℝ) 1) (hc : size c = true) :
    ‖liftP c y‖ ≤ 4 := by
  rw [size,decide_eq_true_eq] at hc
  have ha : (mass (entries c.r):ℝ)+mass (entries c.i) ≤ 4*2^100 := by exact_mod_cast hc
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  exact (add_le_add (norm_input c.r hy) (norm_input c.i hy)).trans (by linarith only [ha])

theorem first (m j n : ℕ) (y : ℝ) :
    coeff m j false n y = (atX (tableAt m (index j) n).r y:ℂ) := by
  simp [coeff,source,sign]

theorem second (m j n : ℕ) (y : ℝ) :
    coeff m j true n y = ((Genista.rawP m (index j) y n).re:ℂ) := by
  cases n with
  | zero =>
    by_cases h : m = 2 <;> simp [coeff,source,sign,Genista.rawP,Wisteria.orient,h,liftP]
  | succ n => simp [coeff,source,sign,Genista.rawP,liftP]

end
end VortexM2.Daphne
