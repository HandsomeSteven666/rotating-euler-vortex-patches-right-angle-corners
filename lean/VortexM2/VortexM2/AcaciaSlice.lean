import VortexM2.SageSlice
import VortexM2.AucubaPanels

open Filter Set
namespace VortexM2.Acacia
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

open Sage (sample sample_eq scale Near)
open Density (mass)
open Alder (value)
open Cedar (Grid)
variable {z₀ c₀ c₁ : ℤ} {v : Grid} {L : Poly}

def line (z c : ℤ) (p : Poly) (a : ℤ) :=
  decide (p.length ≤ 52) && decide (c*mass p ≤ 8*2^110) &&
  decide ((c*sample z p-256*a*scale^51).natAbs ≤ 256*scale.natAbs^51)

def test (z c : ℤ) : Grid → Poly → Bool
  | [], [] => true
  | p::v, a::q => line z c p a && test z c v q
  | _, _ => false

set_option maxRecDepth 8192 in
theorem line_ok (hc : 0 ≤ c₀) (hn : Near x z₀) (ht : line z₀ c₀ A c₁ = true) :
    |(c₀:ℝ)*(terms 0 A).eval x-256*c₁| ≤ 2^19+256 := by
  simp only [line,Bool.and_eq_true,decide_eq_true_eq] at ht
  have he : |(c₀:ℝ)*sample z₀ A-256*(c₁:ℝ)*(scale:ℝ)^51| ≤ (scale:ℝ)^51*256 := by
    have hz : |c₀*sample z₀ A-256*c₁*scale^51| ≤ 256*scale^51 := by
      rw [← Int.natCast_natAbs]
      simpa only [Int.natCast_mul,Nat.cast_ofNat,Int.natCast_pow,Int.natCast_natAbs,abs_of_nonneg (by norm_num [scale] : (0:ℤ) ≤ scale)]
        using (Int.ofNat_le.mpr ht.2)
    rw [mul_comm _ (256:ℝ)]
    exact_mod_cast hz
  have hs : 0 < (scale:ℝ)^51 := pow_pos (by exact_mod_cast (by norm_num [scale] : (0:ℤ) < scale)) _
  rw [sample_eq z₀ ht.1.1,mul_left_comm,mul_comm (256*(c₁:ℝ)),← mul_sub,abs_mul,abs_of_pos hs] at he
  have he' := le_of_mul_le_mul_left he hs
  have hv : (c₀:ℝ)*mass A ≤ 8*2^110 := by exact_mod_cast ht.1.2
  have hh := Calyx.terms_lip hn.real hn.dyad (show 0+A.length ≤ 77 by omega)
  have ha : (0:ℝ) ≤ c₀ := by exact_mod_cast hc
  refine (abs_sub_le _ _ _).trans ((add_le_add le_rfl he').trans ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg ha]
  have hf := mul_le_mul_of_nonneg_left hh ha
  rw [← mul_assoc] at hf
  have hg := mul_le_mul hv (mul_le_mul_of_nonneg_left hn.gap (by norm_num : (0:ℝ) ≤ 8192))
    (by positivity) (by norm_num)
  linarith only [hf.trans hg]

theorem sum_ok (hc : 0 ≤ c₀) (hn : Near x z₀) (ht : test z₀ c₀ v L = true)
    (hy : y ∈ Icc (-1:ℝ) 1) (i : ℕ) :
    |(c₀:ℝ)*value i v x y-256*(terms i L).eval y| ≤ v.length*((2:ℝ)^19+256) := by
  induction v generalizing i L with
  | nil => cases L <;> simp_all [test,value,Cedar.sheet,terms]
  | cons p v ih =>
    cases L with
    | nil => simp [test] at ht
    | cons a q =>
      rw [test,Bool.and_eq_true] at ht
      rw [Alder.sum,Alder.τ,terms,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
        ← chebEval_eq_poly,mul_add,mul_add,← mul_assoc,← mul_assoc (256:ℝ),add_sub_add_comm,← sub_mul,List.length_cons,
        Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (v.length*((2:ℝ)^19+256))]
      refine (abs_add_le _ _).trans (add_le_add ?_ (ih ht.2 (i+1)))
      rw [abs_mul]
      exact (mul_le_mul (line_ok hc hn ht.1) (chebEval_abs_le_one i hy.1 hy.2)
        (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)

end
end VortexM2.Acacia
