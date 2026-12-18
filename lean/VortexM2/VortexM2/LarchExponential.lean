import VortexM2.LarchSurface

open Set hiding prod
namespace VortexM2.Larch
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Cedar (Grid Block row load Exact shape sheet select)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y t a₀ b₀ h l ε δ : ℝ} {v₀ : Grid} {Z W X Y : ℂ}

open Alder (Input outer inner project)
variable {side : Bool}
open Stem (poly code)
open Frond (field)
open Willow (digits)

def coeff (b : Bool) := if b then exp1 else exp0

def top := Stem.finish digits
def factorE : ℝ := top/2^120

def compare (u v : ℕ) :=
  Frond.Block.test field 129 (2^128) (Frond.Block.plus field
    ((code u).scale (2^120)) ((code v).scale (-top)))

set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

theorem low_test : compare digits exp0 = true := by decide +kernel
theorem high_test : compare exp1 digits = true := by decide +kernel

theorem short (b : Bool) : Graded.unpack 24 (coeff b) = Frond.lift (coeff b) := by
  cases b <;> decide +kernel

theorem comparison (hc : compare u v = true) (hx : x ∈ Icc (-1:ℝ) 1) :
    |poly u x-factorE*poly v x| ≤ 1/2^105 := by
  have h := ((Stem.code_ok u).scale (2^120)).plus ((Stem.code_ok v).scale (-top))
  have hh := h.bound hc hx
  push_cast at hh
  rw [abs_le] at hh
  rw [abs_le,factorE]
  constructor <;> linarith only [hh.1,hh.2]

theorem factor_eq : |factorE-Real.exp 1| ≤ 1/2^102 := by
  have h := Willow.growth Willow.checked (show (1:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num)
  rw [poly,Sap.ends_right,show Alder.inner 1 = 1 by norm_num [Alder.inner]] at h
  exact h

theorem factor_size : factorE ∈ Icc (1:ℝ) 3 := by
  have h := abs_le.mp factor_eq
  constructor <;> linarith only [h.1,h.2,Real.exp_one_gt_d9,Real.exp_one_lt_d9]

theorem step_mem (b : Bool) (hx : x ∈ Icc (-1:ℝ) 1) :
    step b x ∈ Ioc 0 (15/2) := by
  have hl : tau b x ≤ 2 := by
    cases b <;> norm_num [tau,base,Alder.inner] <;> linarith only [hx.2]
  refine ⟨Real.exp_pos _,(Real.exp_le_exp.mpr hl).trans ?_⟩
  rw [show (2:ℝ) = (1:ℝ)+1 from by norm_num,Real.exp_add]
  have he : Real.exp 1 ≤ 2719/1000 := by linarith only [Real.exp_one_lt_d9]
  exact (mul_le_mul he he (Real.exp_pos _).le (by norm_num)).trans (by norm_num)

theorem step_error (b : Bool) (hx : x ∈ Icc (-1:ℝ) 1) :
    |poly (coeff b) x-step b x| ≤ 1/2^98 := by
  have h := Willow.growth Willow.checked hx
  have ha : |factorE| ≤ 3 := (abs_of_pos (zero_lt_one.trans_le factor_size.1)).le.trans factor_size.2
  have hd (s : ℝ) (hs : s ∈ Ioc 0 (15/2)) :
      |(factorE-Real.exp 1)*s| ≤ 1/2^102*(15/2) := by
    rw [abs_mul,abs_of_pos hs.1]
    exact mul_le_mul factor_eq hs.2 hs.1.le (by norm_num)
  cases b
  · have hh := hd _ (step_mem false hx)
    have hu : Real.exp 1*step false x = Real.exp (Alder.inner x) := by
      rw [step,← Real.exp_add,tau,base,if_neg (by decide),add_neg_cancel_left]
    rw [sub_mul,hu] at hh
    have hq := comparison low_test hx
    rw [abs_sub_comm] at hq
    apply le_trans (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ |factorE| from
      factor_size.1.trans (le_abs_self _)))
    rw [← abs_mul,mul_sub,coeff,if_neg (by decide)]
    rw [abs_sub_comm] at hh
    exact (abs_sub_le _ _ _).trans ((add_le_add hq ((abs_sub_le _ _ _).trans
      (add_le_add h hh))).trans (by norm_num))
  have hv := mul_le_mul ha h (abs_nonneg _) (by norm_num)
  rw [← abs_mul,mul_sub] at hv
  have hx' := Willow.step_mem hx
  have ht := hd _ (show Real.exp (Alder.inner x) ∈ Ioc 0 (15/2) from
    ⟨hx'.1,hx'.2.trans (by norm_num)⟩)
  rw [sub_mul] at ht
  rw [coeff,if_pos rfl,step,tau,base,if_pos rfl,Real.exp_add]
  exact (abs_sub_le _ _ _).trans ((add_le_add (comparison high_test hx)
    ((abs_sub_le _ _ _).trans (add_le_add hv ht))).trans (by norm_num))

end
end VortexM2.Larch
