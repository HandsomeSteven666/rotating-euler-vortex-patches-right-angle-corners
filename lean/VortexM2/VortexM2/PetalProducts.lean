import VortexM2.PetalSlots

open Filter Set
namespace VortexM2.Petal
noncomputable section
open Sector
open Stem (coeff frequency unit)
open Wall (Poly)
open Bud (angle approx scalar scalar_ok)
open Frond (Pair Represents time)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Frond (read data pole)

def defect (m i j : ℕ) (x : ℝ) :=
  vector m i (time i x)*pole (data m i) j x-anchor m j/4

def branch (m i j : ℕ) (x : ℝ) :=
  (frequency i (time i x):ℂ)*defect m i j x-
    (m:ℂ)*((anchor m j-1)*pole (data m i) j x)

theorem pole_ok (m i j : ℕ) : Represents (read (data m i) j).pole (2^87) (pole (data m i) j) :=
  Frond.pair_ok _ _

theorem quarter (m j : ℕ) :
    Represents (mul (anchorCode m j) (2^85)) (2^208) (fun _ => anchor m j/4) := by
  have h := anchor_ok m j
  constructor
  · apply (h.re.scale _).congr
    intro x
    rw [show anchor m j/4 = anchor m j/(↑(4:ℝ):ℂ) by norm_num,Complex.div_ofReal_re]
    push_cast
    ring
  · apply (h.im.scale _).congr
    intro x
    rw [show anchor m j/4 = anchor m j/(↑(4:ℝ):ℂ) by norm_num,Complex.div_ofReal_im]
    push_cast
    ring

theorem core_ok (m i j : ℕ) : Represents (core m i j) (2^208) (defect m i j) := by
  have h := (val_ok m i).times (pole_ok m i j)
  rw [show (2:ℝ)^121*2^87 = 2^208 by norm_num] at h
  exact sub_ok h (quarter m j)

theorem away_ok (m i j : ℕ) : Represents (away m i j) (2^329) (branch m i j) := by
  have hs : Exact field (Stem.code (coeff i)) (fun x => 2^121*frequency i (time i x)) := by
    apply (Stem.code_ok _).congr
    intro x
    simp [frequency,Stem.evaluated,Stem.inverse]
  have h := realMul_ok hs (core_ok m i j)
  rw [show (2:ℝ)^121*2^208 = 2^329 by norm_num] at h
  have hl := (sub_ok (anchor_ok m j) (anchor_ok m 0)).times (pole_ok m i j)
  rw [zero] at hl
  apply sub_ok h (g:=fun x => (m:ℂ)*((anchor m j-1)*pole (data m i) j x))
  constructor
  · apply (hl.re.scale _).congr
    intro x
    rw [Complex.mul_re (m:ℂ)]
    push_cast
    simp
    ring
  · apply (hl.im.scale _).congr
    intro x
    rw [Complex.mul_im (m:ℂ)]
    push_cast
    simp
    ring

end
end VortexM2.Petal
