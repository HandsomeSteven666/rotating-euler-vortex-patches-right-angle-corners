import VortexM2.ShortFitRoots
import VortexM2.ShortFitExact

open Set MeasureTheory Filter
namespace VortexM2.ShortFit
noncomputable section
open Sector RootGrid

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F G : ℝ → ℝ} {A : Wall.Poly}
variable {p : List ℤ} {α : ℤ}

def evalInt (v : ℤ) : List ℤ → ℤ
  | [] => 0
  | a::p => a*(scale:ℤ)^p.length + v*evalInt v p

def spike (j : ℕ) : ℤ := (zi j:ℤ)-scale
def diff (p : List ℤ) (c : ℕ → ℤ) (j : ℕ) : ℤ :=
  (scale:ℤ)*evalInt (spike j) p - c j * (scale:ℤ)^p.length

def Test (p : List ℤ) (c : ℕ → ℤ) (j : ℕ) : Prop :=
  (diff p c j).natAbs ≤ 2^27 * scale^p.length

instance (p : List ℤ) (c : ℕ → ℤ) (j : ℕ) : Decidable (Test p c j) := by unfold Test;infer_instance

theorem arg_eq (j : ℕ) : (spike j : ℝ) = arg (zi j)*(scale:ℝ) := by
  rw [spike,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,arg,sub_mul,one_mul,
    div_mul_cancel₀ _ scale_pos.ne']

theorem evalInt_eq (j : ℕ) (p : List ℤ) :
    (evalInt (spike j) p : ℝ) = value p (arg (zi j)) * (scale:ℝ)^p.length := by
  have hu : (scale:ℝ) = 2^96 := by rw [scale,Nat.cast_pow,Nat.cast_ofNat]
  induction p with
  | nil => simp [evalInt,value]
  | cons a p ih =>
    rw [evalInt,value,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_mul,ih,
      List.length_cons,pow_succ (scale:ℝ) p.length,arg_eq,← hu]
    have ht := scale_pos
    field_simp
    ring

theorem test_bound {c : ℕ → ℤ} (ht : Test p c j) :
    |value p (arg (zi j))-Canopy.read c j| ≤ 1/2^69 := by
  have hu : (scale:ℝ) = 2^96 := by rw [scale,Nat.cast_pow,Nat.cast_ofNat]
  have he : |(diff p c j:ℝ)| ≤ (2:ℝ)^27 * (scale:ℝ)^p.length := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast (show (diff p c j).natAbs ≤ 2^27*scale^p.length from ht)
  have hp := scale_pos
  have hi : (diff p c j:ℝ) = (value p (arg (zi j))-Canopy.read c j) *
      ((scale:ℝ)*(scale:ℝ)^p.length) := by
    rw [diff,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_mul,Int.cast_pow,
      Int.cast_natCast,evalInt_eq,Canopy.read,← hu]
    field_simp
    ring
  rw [hi,abs_mul,abs_of_pos (by positivity : 0 < (scale:ℝ)*(scale:ℝ)^p.length)] at he
  apply le_of_mul_le_mul_right _ (show 0 < (scale:ℝ)*(scale:ℝ)^p.length by positivity)
  exact he.trans_eq (by rw [hu];ring)

end
end VortexM2.ShortFit
