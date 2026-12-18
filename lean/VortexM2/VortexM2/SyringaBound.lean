import VortexM2.SyringaStability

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

variable {e' r' x' : ℝ} {b₀ w : ℕ → ℂ}

structure Valid (e r : ℝ) (V : ℂ) (b w : ℕ → ℂ) (j : ℕ) : Prop where
  left : ‖b j‖ ≤ 3
  right : ‖b (j+1)‖ ≤ 3
  size : ‖w j‖ ≤ 4
  next_size : ‖w (j+1)‖ ≤ 4
  step : ‖line e r b j+(r:ℂ)*V*w (j+1)-w j‖ ≤ 1/2^62

theorem bound (hm : Match e r x e' r' x' U V)
    (hj : w (j+n) = 0)
    (hw : ∀ i, j ≤ i → i < j+n → Valid e' r' V b₀ w i) :
    ‖fold ((r:ℂ)*U) (line e r b₀) j n-w j‖ ≤ 1/2^60 := by
  induction n generalizing j with
  | zero => simp only [Nat.add_zero] at hj;norm_num [fold,hj]
  | succ n ih =>
    have hc := hw j le_rfl (by omega)
    rw [fold]
    exact stability hm hc.left hc.right hc.next_size
      (ih (j:=j+1) (by rw [show j+1+n=j+(n+1) by omega]; exact hj)
        (fun i hi hu => hw i (by omega) (by omega))) hc.step

theorem value_bound (hm : Match e r x e' r' x' U V) (hj : w (n+1) = 0)
    (hw : ∀ i, i < n+1 → Valid e' r' V b₀ w i)
    (hl : |((x':ℂ)*V^2*w 0).re-a| ≤ 1/2^60) :
    |(evaluate n e r x U b₀).re-a| ≤ 1/10^15 := by
  have he := bound (b₀:=b₀) (w:=w) (j:=0) (n:=n+1) hm (by simpa using hj)
    (fun i _ h => hw i (by simpa using h))
  have hb := (hw 0 (by omega)).size
  have hc := hm.point.mul (hm.vec.mul hm.vec)
  have hd := (hc.mul (Willow.same hb)).gap
  rw [← sq U,← sq V] at hd
  rw [← sq U] at hc
  refine (abs_sub_le _ _ _).trans ((add_le_add le_rfl hl).trans ?_)
  rw [evaluate,← Complex.sub_re]
  refine (add_le_add ((Complex.abs_re_le_norm _).trans
    ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add le_rfl hd)))
    le_rfl).trans ?_
  rw [← mul_sub,norm_mul]
  exact (add_le_add (add_le_add (mul_le_mul hc.exact he (norm_nonneg _) (by norm_num))
    le_rfl) le_rfl).trans (by norm_num)

end
end VortexM2.Syringa
