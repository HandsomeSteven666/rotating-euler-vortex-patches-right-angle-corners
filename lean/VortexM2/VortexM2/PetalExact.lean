import VortexM2.PetalEngine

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

def velocity (m i : ℕ) (t : ℝ) : ℂ :=
  ((approx m i t-Stem.slope (Bud.word m i) i t:ℝ):ℂ)+Complex.I

def shift (m i : ℕ) (t : ℝ) := tangent m i t-vector m i t-velocity m i t
def multiple (m i : ℕ) (t : ℝ) := velocity m i t*vector m i t

theorem val_ok (m i : ℕ) :
    Represents (val m i) (2^121) (fun x => vector m i (time i x)) := by
  constructor
  · apply (code_ok _).congr
    intro x
    simp [vector,evaluated,Stem.inverse]
  · apply (code_ok _).congr
    intro x
    simp [vector,evaluated,Stem.inverse]

theorem der_ok (m : ℕ) (hi : i < 10) :
    Represents (der m i) (2^125) (fun x => tangent m i (time i x)) :=
  ⟨rate_ok _ hi,rate_ok _ hi⟩

theorem rhs_ok (m : ℕ) (hi : i < 10) :
    Represents (rhs m i) (2^125) (fun x => velocity m i (time i x)) := by
  constructor
  · apply (((Stem.code_ok _).scale 16).plus ((Stem.rate_ok _ hi).scale (-1))).congr
    intro x
    simp only [velocity,Complex.add_re,Complex.ofReal_re,Complex.I_re,add_zero,
      approx,Stem.evaluated,Stem.inverse]
    push_cast
    ring
  · apply (scalar_ok _ _).congr
    intro x
    norm_num [velocity]

theorem prod_ok (m : ℕ) (hi : i < 10) :
    Represents (prod m i) (2^246) (fun x => multiple m i (time i x)) := by
  rw [show (2:ℝ)^246 = 2^125*2^121 by norm_num]
  exact (rhs_ok m hi).times (val_ok m i)

theorem lhs_ok (m : ℕ) (hi : i < 10) :
    Represents (lhs m i) (2^125) (fun x => shift m i (time i x)) := by
  have hv := mul_ok (val_ok m i) 16
  rw [show (↑(16:ℤ):ℝ)*2^121 = 2^125 by norm_num] at hv
  exact sub_ok (sub_ok (der_ok m hi) hv) (rhs_ok m hi)

theorem left_ok (m : ℕ) (hi : i < 10) :
    Represents (mul (lhs m i) (m*2^242)) (2^367)
      (fun x => (m:ℂ)*shift m i (time i x)) := by
  have h := lhs_ok m hi
  constructor
  · apply (h.re.scale _).congr
    intro x
    rw [Complex.mul_re]
    push_cast
    simp
    ring
  · apply (h.im.scale _).congr
    intro x
    rw [Complex.mul_im]
    push_cast
    simp
    ring

theorem diff_ok (m : ℕ) (hi : i < 10) :
    Represents (diff m i) (2^367)
      (fun x => (m:ℂ)*shift m i (time i x) -
        (frequency i (time i x):ℂ)*multiple m i (time i x)) := by
  have hs : Exact field (Stem.code (coeff i)) (fun x => 2^121*frequency i (time i x)) := by
    apply (Stem.code_ok _).congr
    intro x
    simp [frequency,Stem.evaluated,Stem.inverse]
  have hh := realMul_ok hs (prod_ok m hi)
  rw [show (2:ℝ)^121*2^246 = 2^367 by norm_num] at hh
  exact sub_ok (left_ok m hi) hh

end
end VortexM2.Petal
