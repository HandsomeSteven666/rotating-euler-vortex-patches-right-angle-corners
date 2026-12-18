import VortexM2.LaburnumResidual

open Filter Set
namespace VortexM2.Laburnum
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

open Frond (Pair Represents time)
open Petal (sub bounded mul sub_ok mul_ok)
open Cassis (Vector)
open Prunus (unit startCode twoCode threeCode)
variable {q q₁ q₂ : Pair} {f g : ℝ → ℂ} {w v : Vector}

open Cotinus (responseAt mix_deriv)

def primitive (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (i : ℕ) (x : ℝ) :=
  responseAt m F d (fun n => (x:ℂ)*liftP (tableAt m i n) (position i (Sorbus.time d x)))

theorem deriv (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (i : ℕ) (hx : 0 < x) :
    HasDerivAt (primitive m F d i)
      (responseAt m F d (valueB m i (position i (Sorbus.time d x)))) x := by
  have ht : HasDerivAt (Sorbus.time d) (-x⁻¹) x :=
    (Real.hasDerivAt_log hx.ne').const_sub (Sap.time d)
  have h (n : ℕ) := ((hasDerivAt_id' x).ofReal_comp).mul
    ((lift_deriv (tableAt m i n) i (Sorbus.time d x)).scomp x ht)
  have hv (n : ℕ) : HasDerivAt
      (fun u : ℝ => (u:ℂ)*liftP (tableAt m i n) (position i (Sorbus.time d u)))
      (valueB m i (position i (Sorbus.time d x)) n) x := by
    convert h n using 1
    simp only [valueB,Complex.real_smul,Function.comp_apply]
    push_cast
    have hh : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    field_simp
    ring
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (mix_deriv (b:=fun u n => (u:ℂ)*liftP (tableAt m i n) (position i (Sorbus.time d u)))
      hv (d/m) (Maple.vector m F d))

theorem adjacent (hm : m ∈ Icc 2 3) (hi : i < 8) (ht : Sorbus.time d x = knot (i+1))
    (F : ℝ → ℝ) : primitive m F d i x = primitive m F d (i+1) x := by
  have hh := joint_passed hm hi
  simp only [joined,List.all_eq_true,List.mem_range] at hh
  have h (n : ℕ) (hn : n < 17) : liftP (tableAt m i n) 1 =
      liftP (tableAt m (i+1) n) (-1) := agree (hh n hn)
  have ht₁ : position i (knot (i+1)) = 1 := by
    change 2/Sap.span i*Sap.span i-1 = 1
    rw [div_mul_cancel₀ _ (Sap.positive i).ne']
    norm_num
  have ht₂ : position (i+1) (knot (i+1)) = -1 := by simp [position]
  have ha (T : ℂ) : Cotinus.term (d/m) T (fun n => (x:ℂ)*liftP (tableAt m i n) 1) =
      Cotinus.term (d/m) T (fun n => (x:ℂ)*liftP (tableAt m (i+1) n) (-1)) := by
    simp only [Cotinus.term,h 0 (by decide),h 1 (by decide)]
    apply congrArg
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_range] at hn
    simp only [Cotinus.weight,h (n+1) (by omega),h (n+1+1) (by omega)]
  simp only [primitive,ht,ht₁,ht₂,responseAt,Cotinus.mix,ha]

end
end VortexM2.Laburnum
