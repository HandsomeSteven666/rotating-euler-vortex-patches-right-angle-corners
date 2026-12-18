import VortexM2.DaphneStep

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

set_option exponentiation.threshold 16384

def total (m j : ℕ) (w : List Vector) (u : ℕ) :=
  Block.plus field (((fixed j).times ((vec m j).times (vec m j))).times (code (row w 0))).re
    ((raw u).scale (-(2^327)))

def passes (m j : ℕ) (w : List Vector) (u : ℕ) :=
  Block.test field 457 (2^350) (total m j w u)

def length (p : Bool) := if p then 30 else 15

def valid (m j : ℕ) (p : Bool) (w : List Vector) (u : ℕ) :=
  decide (w.length = length p+1) &&
    (List.range (length p+1)).all (check m j p w) && passes m j w u

theorem total_ok (m j : ℕ) (w : List Vector) (u : ℕ) :
    Exact field (total m j w u) (fun z =>
      2^428*(((point j:ℂ)*(v m j z)^2*view w z 0).re-atX u z)) := by
  have hh := ((fixed_ok j).times ((vec_ok m j).times (vec_ok m j))).times (code_ok (row w 0))
  apply (hh.re.plus ((exact_raw u).scale (-(2^327)))).congr
  intro z
  rw [view,sq]
  push_cast
  ring

theorem finish (hy : y ∈ Icc (-1:ℝ) 1) (hc : passes m j w u₀ = true) :
    |((point j:ℂ)*(v m j y)^2*view w y 0).re-atX u₀ y| ≤ 1/2^60 := by
  have hh := (total_ok m j w u₀).bound hc hy
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^428)] at hh
  norm_num only [Nat.cast_pow,Nat.cast_ofNat] at hh
  linarith only [hh]

theorem last (w : List Vector) (y : ℝ) : view w y w.length = 0 := by
  have h : row w w.length = ⟨0,0⟩ := by
    simp [row,List.getD_eq_getElem?_getD]
  rw [view,h]
  have he : entries 0 = [] := by rfl
  apply Complex.ext <;> simp [liftP,atX,he,terms]

open Myrica (site)
open Buxus (atZ Fits cut actual)
def realValue (m : ℕ) (F : ℝ → ℝ) (j : ℕ) (p : Bool) (y : ℝ) :=
  if p then Genista.primitive m F (site y) (index j) (cut j)
  else Laburnum.primitive m F (site y) (index j) (cut j)

theorem represent (m : ℕ) (F : ℝ → ℝ) (j : ℕ) (p : Bool) (y : ℝ) :
    realValue m F j p y =
      (Syringa.evaluate (length p) (site y/m) (actual (site y) m j p) (cut j)
        (Maple.vector m F (site y)) (moment m j p (atZ j y))).re := by
  cases p
  · rw [realValue,if_neg (by decide),Syringa.correction]
    rw [show moment m j false (atZ j y) = fun n =>
      (atX (tableAt m (index j) n).r (atZ j y):ℂ) from funext fun n => first m j n _]
    rfl
  rw [realValue,if_pos rfl,Syringa.leading]
  rw [show moment m j true (atZ j y) = fun n =>
    ((Genista.rawP m (index j) (atZ j y) n).re:ℂ) from funext fun n => second m j n _]
  rfl

theorem apply_valid (hp : Profile m F M) (hj : j < 8) (hy : y ∈ Icc (-1:ℝ) 1)
    (hf : Fits j y) (hc : valid m j p w u₀ = true) :
    |realValue m F j p y-atX u₀ (atZ j y)| ≤ 1/10^15 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hz := Buxus.covered hf
  have ht := last w (atZ j y)
  rw [hc.1.1] at ht
  rw [represent]
  exact Syringa.value_bound (Buxus.matched hp hj hy hf p) ht
    (fun i hi => sound hz (List.all_eq_true.mp hc.1.2 i (List.mem_range.mpr hi))) (finish hz hc.2)

end
end VortexM2.Daphne
