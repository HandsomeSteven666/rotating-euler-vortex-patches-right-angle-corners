import VortexM2.MapleReduce

open Filter Set
namespace VortexM2.Maple
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord lead vertex Witness Packet)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def vector (m : ℕ) (F : ℝ → ℝ) (s : ℝ) :=
  (conj (mfoldPolarPoint m s (F s))-1)/((s/m:ℝ):ℂ)

def pick (p : Bool) (H : ℂ) := if p then H else conj H

theorem pick_norm (p : Bool) (H : ℂ) : ‖pick p H‖ = ‖H‖ := by
  cases p <;> simp [pick]

theorem gap_eq (m k : ℕ) (F : ℝ → ℝ) (d x : ℝ) (p : Bool) :
    gap m k F d x p =
      -(pick p (vector m F d))*Clover.direction m k (d*x) := by
  cases p <;> simp [gap,step,pick,vertex,vector,← neg_div,neg_sub]

theorem zero_direction (m : ℕ) (s : ℝ) :
    Clover.direction m 0 s = polarUnit (s/m) := by simp [Clover.direction,Orbit.angle]

theorem recover (m : ℕ) (F : ℝ → ℝ) (s : ℝ) :
    polarUnit (s/m)*conj (mfoldPolarPoint m s (F s)) = (rad m (F s):ℂ) := by
  rw [mfoldPolarPoint,map_mul,Complex.conj_ofReal,mul_left_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,polarUnit_norm,one_pow,Complex.ofReal_one,mul_one]
  rfl

theorem base_zero (hx : 0 < x) (m : ℕ) (F : ℝ → ℝ) (d : ℝ) :
    base m 0 F d x = x*Clover.direction m 0 (d*x)*vector m F (d*x) := by
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [base,Clover.phase,chord,zero_direction,scale,if_pos rfl,Complex.ofReal_one,one_mul,one_mul,
    vector,show (↑(d*x/(m:ℝ)):ℂ) = (x:ℂ)*↑(d/m:ℝ) by push_cast; ring,← recover m F (d*x)]
  rw [← mul_div_assoc ((x:ℂ)*_),mul_assoc (x:ℂ),mul_div_mul_left _ _ hn]
  ring

theorem base_other (hm : 2 ≤ m) (hk : k ≠ 0) (hd : 0 < d) (x : ℝ) (F : ℝ → ℝ) :
    base m k F d x = (rad m (F (d*x)):ℂ)-Clover.direction m k (d*x) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn : (↑(d/m:ℝ):ℂ) ≠ 0 := by exact_mod_cast (div_pos hd hp).ne'
  rw [base,Clover.phase,chord,scale,if_neg hk,one_mul,mul_div_cancel₀ _ hn]

theorem vector_size (hm : 2 ≤ m) (hg : Bridge.Frame P F M) (hd : d ∈ Ioc 0 Real.pi) :
    ‖vector m F d‖ ≤ 6 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he := div_pos hd.1 hp
  rw [vector,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,div_le_iff₀ he,
    norm_sub_rev]
  exact Clover.vertex_close hg hd m true

theorem gap_size (hm : 2 ≤ m) (hg : Bridge.Frame P F M) (hd : d ∈ Ioc 0 Real.pi)
    (k : ℕ) (x : ℝ) (p : Bool) : ‖gap m k F d x p‖ ≤ 6 := by
  rw [gap_eq,norm_mul,norm_neg,pick_norm,Clover.direction,polarUnit_norm,mul_one]
  exact vector_size hm hg hd

end
end VortexM2.Maple
