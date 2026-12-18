import VortexM2.SyringaSeries

open Filter Set
namespace VortexM2.Syringa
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

theorem nonmain (e x : ℝ) (U : ℂ) (b : ℕ → ℂ) :
    2*Cotinus.term e (-U) (fun n => (x:ℂ)*b n) = evaluate 15 e e x U b := by
  rw [Cotinus.term,split,mul_add,Finset.mul_sum]
  refine congrArg₂ (·+·) ?_ (Finset.sum_congr rfl ?_)
  · rw [line];ring
  intro j _
  rw [line,Cotinus.weight,mul_pow]
  ring

theorem central (e x : ℝ) (U : ℂ) (b : ℕ → ℂ) :
    2*Wisteria.term e (-U) (Wisteria.scaled x (fun n => (x:ℂ)*((2:ℂ)^n*b n))) =
      evaluate 30 e (2/x) x U b := by
  rw [Wisteria.term,split,mul_add,Finset.mul_sum]
  refine congrArg₂ (·+·) ?_ (Finset.sum_congr rfl ?_)
  · rw [line];simp only [Wisteria.scaled];push_cast;ring
  intro j _
  rw [line,Wisteria.factor,mul_pow]
  simp only [Wisteria.scaled,Complex.ofReal_div,Complex.ofReal_ofNat,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv,
    mul_pow]
  ring

open Laburnum (tableAt liftP atX)
open Sorbus (time)

theorem correction (m : ℕ) (F : ℝ → ℝ) (d x : ℝ) (i : ℕ) :
    Laburnum.primitive m F d i x =
      (evaluate 15 (d/m) (d/m) x (Maple.vector m F d)
        (fun n => (atX (tableAt m i n).r (position i (time d x)):ℂ))).re := by
  let b := fun n => liftP (tableAt m i n) (position i (time d x))
  exact paired 15 (d/m) (d/m) x (Maple.vector m F d) b _ _
    (nonmain _ _ _ _) (nonmain _ _ _ _)

theorem leading (m : ℕ) (F : ℝ → ℝ) (d x : ℝ) (i : ℕ) :
    Genista.primitive m F d i x =
      (evaluate 30 (d/m) (2/x) x (Maple.vector m F d)
        (fun n => ((Genista.rawP m i (position i (time d x)) n).re:ℂ))).re := by
  let b := Genista.rawP m i (position i (time d x))
  exact paired 30 (d/m) (2/x) x (Maple.vector m F d) b _ _
    (central _ _ _ _) (central _ _ _ _)

end
end VortexM2.Syringa
