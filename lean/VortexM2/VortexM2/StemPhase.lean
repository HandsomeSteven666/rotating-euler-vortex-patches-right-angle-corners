import VortexM2.StemPacked

open Filter Set
namespace VortexM2.Stem
noncomputable section
open Sector
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def phase (m j : ℕ) (t : ℝ) := 2*Orbit.angle m j (Grove.angle t)
def trueValue (m j : ℕ) (t : ℝ) := polarUnit (phase m j t)
def undo (m j : ℕ) (t : ℝ) := polarUnit (-phase m j t)

theorem polar_exp (s : ℝ) : polarUnit s = Complex.exp ((s:ℂ)*Complex.I) := by
  apply Complex.ext <;> simp [polarUnit,Complex.exp_re,Complex.exp_im]

theorem polar_deriv (s : ℝ) :
    HasDerivAt polarUnit (polarUnit s*Complex.I) s := by
  rw [show polarUnit = fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I) from funext polar_exp]
  simpa only [Complex.ofReal_one,one_mul] using
    (((hasDerivAt_id' s).ofReal_comp).mul_const Complex.I).cexp

theorem polar_lip (a b : ℝ) : ‖polarUnit a-polarUnit b‖ ≤ |a-b| := by
  have he := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (polar_deriv t).hasDerivWithinAt)
    (fun t _ => (show ‖polarUnit t*Complex.I‖ ≤ 1 by
      rw [norm_mul,polarUnit_norm,Complex.norm_I,one_mul]))
    (mem_univ b) (mem_univ a)
  rwa [one_mul,Real.norm_eq_abs] at he

theorem angle_deriv (t : ℝ) : HasDerivAt Grove.angle (-Grove.angle t) t := by
  have ht := ((hasDerivAt_id' t).neg.exp).const_mul Real.pi
  simpa only [Grove.angle,mul_one,mul_neg] using ht

theorem undo_deriv (m j : ℕ) (t : ℝ) : HasDerivAt (undo m j)
    (undo m j t * ((2*Grove.angle t/m:ℝ):ℂ)*Complex.I) t := by
  have ht : HasDerivAt (fun s => -phase m j s) (2*Grove.angle t/m) t := by
    have hv := ((((angle_deriv t).const_add (2*Real.pi*j)).div_const (m:ℝ)).const_mul 2).neg
    convert hv using 1
    ring
  have he := (ht.ofReal_comp.mul_const Complex.I).cexp
  rw [show undo m j = fun t => Complex.exp (((-phase m j t:ℝ):ℂ)*Complex.I) from
    funext (fun _ => polar_exp _),mul_assoc]
  exact he

theorem undo_eq (m j : ℕ) (t : ℝ) (v : ℂ) :
    ‖v-trueValue m j t‖ = ‖undo m j t*v-1‖ := by
  have he : undo m j t*trueValue m j t = 1 := by
    rw [undo,trueValue,← polarUnit_add,neg_add_cancel]
    apply Complex.ext <;> simp [polarUnit]
  rw [← he,← mul_sub,norm_mul,undo,polarUnit_norm,one_mul]

theorem true_change (hm : m ∈ Icc 2 3) (ht : t ∈ Icc (0:ℝ) 128) (j : ℕ) :
    ‖(Frond.turn m j t)^2-trueValue m j t‖ ≤ 1/2^144 := by
  have hh := Mask.near ht
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
  rw [Frond.turn,polarUnit_pow,Nat.cast_ofNat,trueValue]
  refine (polar_lip _ _).trans ?_
  rw [phase,Orbit.angle,Orbit.angle,← mul_sub,← sub_div,add_sub_add_left_eq_sub,
    abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by linarith only [hp] :
      (0:ℝ) < m),abs_of_nonpos (sub_nonpos.mpr hh.le),← mul_div_assoc,div_le_iff₀
      (by linarith only [hp])]
  linarith only [hh.gap,hp,hh.domain.2,Real.pi_lt_four]

end
end VortexM2.Stem
