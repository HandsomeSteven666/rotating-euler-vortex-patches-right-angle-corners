import VortexM2.StemPhase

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

def vector (m j i : ℕ) (t : ℝ) : ℂ :=
  ⟨evaluated (re m j i) i t,evaluated (im m j i) i t⟩

def tangent (m j i : ℕ) (t : ℝ) : ℂ :=
  ⟨slope (re m j i) i t,slope (im m j i) i t⟩

def velocity (m j i : ℕ) (t : ℝ) : ℂ :=
  (m:ℂ)*tangent m j i t + Complex.I*((2*Grove.angle t:ℝ):ℂ)*vector m j i t

theorem vector_deriv (m j i : ℕ) (t : ℝ) :
    HasDerivAt (vector m j i) (tangent m j i t) t := by
  have he := (derive (re m j i) i t).ofReal_comp.add
    ((derive (im m j i) i t).ofReal_comp.mul_const Complex.I)
  convert he using 1
  · funext x
    apply Complex.ext <;> simp [vector]
  · apply Complex.ext <;> simp [tangent]

theorem movement (hm : m ∈ Icc 2 3) (hi : i < 10) (hj : j < m)
    (ht : t ∈ Icc (knot i) (knot (i+1))) : ‖velocity m j i t‖ ≤ 1/2^96 := by
  have h := verified hm hi hj
  simp only [pass,Bool.and_eq_true] at h
  have hx := Frond.position_mem ht
  have hh := exact_dynamics hi ht h.1.2 (by norm_num) (details h.1.1.2 hx).2.1
  have hv := exact_dynamics hi ht h.2 (by norm_num) (details h.1.1.1 hx).2.1
  push_cast at hh hv
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have he : (velocity m j i t).re =
      (m:ℝ)*slope (re m j i) i t + (-2)*Grove.angle t*evaluated (im m j i) i t := by
    simp [velocity,tangent,vector,Complex.mul_re,Complex.mul_im]
  have hf : (velocity m j i t).im =
      (m:ℝ)*slope (im m j i) i t + 2*Grove.angle t*evaluated (re m j i) i t := by
    simp [velocity,tangent,vector,Complex.mul_re,Complex.mul_im]
  rw [he,hf]
  exact (add_le_add hh hv).trans (by norm_num)

def corrected (m j i : ℕ) (t : ℝ) := undo m j t * vector m j i t

theorem corrected_deriv (hm : m ∈ Icc 2 3) (j i : ℕ) (t : ℝ) :
    HasDerivAt (corrected m j i) (undo m j t * velocity m j i t / m) t := by
  have hp : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by obtain ⟨_,_⟩ := hm;omega)
  have he := (undo_deriv m j t).mul (vector_deriv m j i t)
  convert he using 1
  rw [velocity]
  push_cast
  field_simp
  ring

theorem move (hm : m ∈ Icc 2 3) (hi : i < 10) (hj : j < m)
    (ht : t ∈ Icc (knot i) (knot (i+1))) :
    ‖vector m j i t-trueValue m j t‖ ≤
      ‖vector m j i (knot i)-trueValue m j (knot i)‖ + 1/2^90 := by
  have hd (s : ℝ) (_ : s ∈ Icc (knot i) (knot (i+1))) :=
    (corrected_deriv hm j i s).hasDerivWithinAt (s:=Icc (knot i) (knot (i+1)))
  have hb (s : ℝ) (hs : s ∈ Icc (knot i) (knot (i+1))) :
      ‖undo m j s * velocity m j i s / m‖ ≤ 1/2^97 := by
    have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
    rw [norm_div,norm_mul,undo,polarUnit_norm,one_mul,Complex.norm_natCast,
      div_le_iff₀ (by linarith only [hp])]
    linarith only [movement hm hi hj hs,hp]
  have hx := (convex_Icc (knot i) (knot (i+1))).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hx
  have hu := ht.2.trans (Sap.knot_mono.monotone (show i+1 ≤ 10 by omega))
  have hl := Sap.knot_mono.monotone (Nat.zero_le i)
  rw [show knot 10 = 128 by norm_num [knot]] at hu
  rw [knot] at hl
  rw [undo_eq,undo_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (corrected m j i (knot i)) _).trans ?_
  change ‖corrected m j i t - corrected m j i (knot i)‖ + _ ≤ _
  change _ ≤ ‖corrected m j i (knot i)-1‖+1/2^90
  linarith only [hx,hu,hl]

end
end VortexM2.Stem
