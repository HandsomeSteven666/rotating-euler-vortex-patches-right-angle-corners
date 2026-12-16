import VortexM2.OrbitTurn

open Set MeasureTheory Filter
namespace VortexM2.Orbit
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m k n j : ℕ}

open Primitive (root center rad sq)

def angle (m k : ℕ) (s : ℝ) := (2*Real.pi*k+s)/m

theorem center_eq (m k : ℕ) (s : ℝ) :
    center m k s 0 = polarUnit (angle m k s) := by
  have hr : root m = polarUnit (2*Real.pi/m) := by
    rw [root,show 2*(Real.pi:ℂ)*Complex.I/(m:ℂ) =
        (((2*Real.pi/(m:ℝ)):ℝ):ℂ)*Complex.I by push_cast; ring]
    apply Complex.ext <;> simp [Complex.exp_re,Complex.exp_im,polarUnit]
  rw [Primitive.center,hr,polarUnit_pow,mfoldPolarPoint,zero_div,neg_zero,Real.exp_zero,
    Complex.ofReal_one,one_mul,← polarUnit_add,angle]
  congr 1
  ring

theorem unit_center (m k : ℕ) (s : ℝ) :
    (center m k s 0).re^2 + (center m k s 0).im^2 = 1 := by
  rw [center_eq]
  exact Real.cos_sq_add_sin_sq _

theorem rad_zero (m : ℕ) : rad m 0 = 1 := by simp [Primitive.rad]

theorem strict (hm : 1 ≤ m) (hk : k ∈ Finset.range m) (hs : Real.cos s < 1) :
    (center m k s 0).re < 1 := by
  have h := Primitive.sq_pos hm hk hs 0 0
  rw [Primitive.sq,rad_zero] at h
  linarith only [unit_center m k s,h]

def effect (m k : ℕ) (s r : ℝ) :=
  term (Real.cos (angle m k s)) (Real.sin (angle m k s)) r

theorem effect_eq (hm : 1 ≤ m) (hk : k ∈ Finset.range m) (hs : Real.cos s < 1)
    (y : ℝ) :
    1 - weight m y + weight m y*Real.log (sq m k s 0 y) - Real.log (sq m k s 0 0) -
      2*(Primitive.translated (center m k s 0).re (center m k s 0).im (rad m y) -
         Primitive.translated (center m k s 0).re (center m k s 0).im (rad m 0)) =
      effect m k s (rad m y) := by
  rw [← Primitive.rad_sq, Primitive.sq, Primitive.sq, rad_zero,
    term_eq (strict hm hk hs) (unit_center m k s) (show 0 < rad m y from Real.exp_pos _),center_eq]
  rfl

end
end VortexM2.Orbit
