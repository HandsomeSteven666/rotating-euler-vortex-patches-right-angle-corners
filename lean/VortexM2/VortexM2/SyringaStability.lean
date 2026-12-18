import VortexM2.SyringaTransform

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

open Willow (Close)
variable {e' r' x' : ℝ} {b₀ : ℕ → ℂ}

structure Match (e r x e' r' x' : ℝ) (U V : ℂ) : Prop where
  small : Close (e:ℂ) (e':ℂ) 1 (1/2^74)
  ratio : Close (r:ℂ) (r':ℂ) (3/10) (1/2^74)
  point : Close (x:ℂ) (x':ℂ) 97 (1/2^74)
  vec : Close U V 2 (1/2^74)

theorem term_gap (hm : Match e r x e' r' x' U V)
    (hb : ‖b₀ j‖ ≤ 3) (hc : ‖b₀ (j+1)‖ ≤ 3) :
    ‖line e r b₀ j-line e' r' b₀ j‖ ≤ 24/2^74 := by
  cases j with
  | zero =>
    have hh := ((Willow.same (show ‖(2:ℂ)‖ ≤ 2 by norm_num)).mul hm.ratio).mul (Willow.same hc)
    exact (hh.sub (hm.small.mul (Willow.same hb))).gap.trans (by norm_num)
  | succ n =>
    have hn (k : ℕ) : ‖(↑(k+1:ℕ):ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv,Complex.norm_natCast,inv_le_one₀ (by positivity)]
      exact_mod_cast (by omega : 1 ≤ k+1)
    have ha := (hm.small.mul (Willow.same hb)).mul (Willow.same (hn n))
    have hd := (hm.ratio.mul (Willow.same hc)).mul (Willow.same (hn (n+1)))
    have hf := ((Willow.same (show ‖(4:ℂ)‖ ≤ 4 by norm_num)).mul (ha.add hd)).mul
      (Willow.same (hn (n+2)))
    simp only [line,div_eq_mul_inv]
    exact hf.gap.trans (by norm_num)

theorem stability (hm : Match e r x e' r' x' U V)
    (hb : ‖b₀ j‖ ≤ 3) (hc : ‖b₀ (j+1)‖ ≤ 3)
    (hz : ‖Z‖ ≤ 4) (hd : ‖W-Z‖ ≤ 1/2^60)
    (hg : ‖line e' r' b₀ j+(r':ℂ)*V*Z-Y‖ ≤ 1/2^62) :
    ‖line e r b₀ j+(r:ℂ)*U*W-Y‖ ≤ 1/2^60 := by
  have hs := hm.ratio.mul hm.vec
  have ha : ‖(r:ℂ)*U*W-(r:ℂ)*U*Z‖ ≤ 3/10*2*(1/2^60) := by
    rw [← mul_sub,norm_mul]
    exact mul_le_mul hs.exact hd (norm_nonneg _) (by norm_num)
  have hh := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add ha (hs.mul (Willow.same hz)).gap)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add le_rfl hg).trans ?_)
  rw [add_sub_add_comm]
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add (term_gap hm hb hc) hh))
    le_rfl).trans (by norm_num)

end
end VortexM2.Syringa
