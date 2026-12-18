import VortexM2.GenistaResidual

open Filter Set
namespace VortexM2.Genista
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
open Petal (sub bounded mul sub_ok mul_ok)
open Cassis (Vector)
open Wisteria (Band scaled mix orient moments)
open Laburnum (liftP rateP atX rate)
open Sorbus (time)
variable {q q₁ q₂ : Pair} {f g : ℝ → ℂ} {w v : Vector}


def primitive (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (i : ℕ) (x : ℝ) :=
  (mix (d/m) (Maple.vector m F d) (scaled x (fun n => (x:ℂ)*valueP m i (position i (time d x)) n))).re

theorem raw_deriv (m i n : ℕ) (t : ℝ) :
    HasDerivAt (fun u => rawP m i (position i u) n) (rawD m i (position i t) n) t := by
  cases n with
  | zero =>
    have hh := Laburnum.lift_deriv (Laburnum.tableAt m i 0) i t
    simp only [rawP,rawD,orient]
    by_cases hm : m = 2
    · simp only [if_pos hm];exact hh
    simp only [if_neg hm];exact hh.neg
  | succ n => exact Laburnum.lift_deriv _ _ _

theorem deriv (m : ℕ) (F : ℝ → ℝ) (d : ℝ) (i : ℕ) (hx : 0 < x) :
    HasDerivAt (primitive m F d i) (approx m F d i x) x := by
  let b := fun u : ℝ => scaled u (fun n => (u:ℂ)*valueP m i (position i (time d u)) n)
  have hv (n : ℕ) : HasDerivAt (fun u => b u n)
      (scaled x (valueB m i (position i (time d x))) n) x := by
    have hf : HasDerivAt (fun t => valueP m i (position i t) n)
        (valueD m i (position i (time d x)) n) (time d x) :=
      (raw_deriv m i n (time d x)).const_mul _
    have he := Wisteria.by_parts hx hf n
    convert he using 1
    simp only [scaled,valueB,valueD,rawB,valueP]
    ring
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (Wisteria.mix_deriv (b:=b) hv (d/m) (Maple.vector m F d))

theorem equal (hm : m ∈ Icc 2 3) (hi : i < 6) (hn : n ≤ 31) :
    valueP m i 1 n = valueP m (i+1) (-1) n := by
  rw [valueP,valueP]
  cases n with
  | zero =>
    have hh := Laburnum.joint_passed hm (show i < 8 by omega)
    simp only [Laburnum.joined,List.all_eq_true,List.mem_range] at hh
    rw [rawP,rawP,Laburnum.agree (hh 0 (by decide))]
  | succ n =>
    have hh := linked hm hi
    simp only [joint,List.all_eq_true,List.mem_range] at hh
    rw [rawP,rawP,Laburnum.agree (hh n (by omega))]

theorem adjacent (hm : m ∈ Icc 2 3) (hi : i < 6) (ht : time d x = knot (i+1))
    (F : ℝ → ℝ) : primitive m F d i x = primitive m F d (i+1) x := by
  have ht₁ : position i (knot (i+1)) = 1 := by
    change 2/Sap.span i*Sap.span i-1 = 1
    rw [div_mul_cancel₀ _ (Sap.positive i).ne']
    norm_num
  have ht₂ : position (i+1) (knot (i+1)) = -1 := by simp [position]
  have ha (T : ℂ) :
      Wisteria.term (d/m) T (scaled x (fun n => (x:ℂ)*valueP m i 1 n)) =
      Wisteria.term (d/m) T (scaled x (fun n => (x:ℂ)*valueP m (i+1) (-1) n)) := by
    simp only [Wisteria.term,scaled,equal hm hi (by decide : 0 ≤ 31),
      equal hm hi (by decide : 1 ≤ 31)]
    apply congrArg
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_range] at hn
    simp only [Wisteria.factor,scaled,equal hm hi (show n+1 ≤ 31 by omega),
      equal hm hi (show n+1+1 ≤ 31 by omega)]
  simp only [primitive,ht,ht₁,ht₂,mix,ha]

end
end VortexM2.Genista
