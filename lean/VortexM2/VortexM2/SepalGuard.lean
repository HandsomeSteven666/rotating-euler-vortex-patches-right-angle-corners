import VortexM2.SepalHeight

open Filter Set
namespace VortexM2.Sepal
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Primitive (rad)
open Lens (root)

def scale (j : ℕ) (x : ℝ) := if j = 0 then x else 1

theorem scale_pos (j : ℕ) (hx : 0 < x) : 0 < scale j x := by unfold scale;split <;> positivity

theorem scale_ge (j : ℕ) (hx : 0 < x) (hu : x ≤ 2) : x ≤ 2*scale j x := by
  unfold scale
  split <;> linarith only [hx,hu]

theorem split_unit (m j : ℕ) (s : ℝ) :
    polarUnit (Orbit.angle m j s) = root m j*polarUnit (s/m) := by
  rw [Lens.root_eq,← polarUnit_add,Orbit.angle,Orbit.angle,add_zero,add_div]

theorem off (hm : m ∈ Icc 2 3) (hj : j < m) (hn : j ≠ 0) (hr : 0 ≤ r) :
    1 ≤ ‖(r:ℂ)-root m j‖ := by
  have hp : 0 < j := Nat.pos_of_ne_zero hn
  have hh : Real.pi/2 ≤ Orbit.angle m j 0 ∧ Orbit.angle m j 0 ≤ 3*Real.pi/2 := by
    obtain ⟨hl,hu⟩ := hm
    have ha : 4*(j:ℝ) ≤ 3*m := by exact_mod_cast (show 4*j ≤ 3*m by omega)
    have hb : (m:ℝ) ≤ 4*j := by exact_mod_cast (show m ≤ 4*j by omega)
    rw [Orbit.angle,add_zero]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hb Real.pi_pos.le]
    · rw [div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left ha Real.pi_pos.le]
  have hc := Lens.re_nonpos _ hh
  rw [Lens.root_eq]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,polarUnit]
  dsimp only
  linarith only [Real.sin_sq_add_cos_sq (Orbit.angle m j 0),sq_nonneg r,
    mul_nonpos_of_nonneg_of_nonpos hr hc]

theorem guard (hm : m ∈ Icc 2 3) (hj : j < m) (hs : s ∈ Ioc 0 Real.pi) (hr : 0 ≤ r) :
    scale j (s/m)/4 ≤ ‖(r:ℂ)-polarUnit (Orbit.angle m j s)‖ := by
  have hd := Sap.distance hm.1 hj hs hr
  have hp : 0 < s/m := div_pos hs.1 (by exact_mod_cast (by omega : 0 < m))
  rw [scale]
  split
  · linarith only [hd,hp]
  next hn =>
    have hc := Stem.polar_lip (Orbit.angle m j 0) (Orbit.angle m j s)
    rw [← Lens.root_eq,Orbit.angle,Orbit.angle,add_zero,add_div,sub_add_cancel_left,abs_neg,
      abs_of_pos hp] at hc
    have hv := (off hm hj hn hr).trans
      (norm_sub_le_norm_sub_add_norm_sub _ (polarUnit (Orbit.angle m j s)) _)
    rw [norm_sub_rev (polarUnit (Orbit.angle m j s))] at hv
    rw [Orbit.angle,add_div] at hv hd ⊢
    linarith only [hc,hv,hd]

end
end VortexM2.Sepal
