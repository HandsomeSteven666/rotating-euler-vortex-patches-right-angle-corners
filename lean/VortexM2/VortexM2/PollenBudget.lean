import VortexM2.PollenPower

open Filter Set
namespace VortexM2.Pollen
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Bud (angle approx)
open BoundaryLog (unitStep width target)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {v w : ℕ → ℝ}

theorem taylor_change (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) (hh : ‖U-V‖ ≤ eps)
    (hx : |x| ≤ 1) (he : |x-y| ≤ eps) (ha : |a| ≤ 32) (hd : |a-b| ≤ eps)
    (hn : n < 10) : |weight U x n*a-weight V y n*b| ≤ 1/2^52 := by
  have hb : |b| ≤ 33 := by
    have ht := abs_sub_le b a 0
    rw [sub_zero,sub_zero,abs_sub_comm b a] at ht
    unfold eps at hd
    linarith only [ha,ht,hd]
  exact (product (weight_bound hu (hx.trans (by norm_num)) n) hb
    (weight_close hu hv hh hx he hn) hd).trans (by norm_num [eps])

theorem start_change (hm : m ∈ Icc 2 3) (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1)
    (hh : ‖U-V‖ ≤ eps) (ha : |a| ≤ 2) (hd : |a-b| ≤ eps) :
    |start m U a-start m V b| ≤ 1/2^60 := by
  have hb : |b| ≤ 3 := by
    have ht := abs_sub_le b a 0
    rw [sub_zero,sub_zero,abs_sub_comm b a] at ht
    unfold eps at hd
    linarith only [ha,ht,hd]
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
  have hl : |-(576/(m:ℝ))| ≤ 576 := by
    rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ 576/(m:ℝ))]
    exact div_le_self (by norm_num) (by linarith only [hp])
  rw [start,start,mul_assoc,mul_assoc,← mul_sub,abs_mul]
  have he := product (real_bound hu 0) hb (re_close hu hv hh (by decide : 0 ≤ 10)) hd
  exact (mul_le_mul hl he (abs_nonneg _) (by norm_num)).trans (by norm_num [eps])

theorem sum_change (hm : m ∈ Icc 2 3) (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) (hh : ‖U-V‖ ≤ eps)
    (hx : |x| ≤ 1) (he : |x-y| ≤ eps) (ha : |a| ≤ 2) (hd : |a-b| ≤ eps)
    (hc : ∀ n < 10, |v n| ≤ 32) (hk : ∀ n < 10, |v n-w n| ≤ eps) :
    |sum m U x a v-sum m V y b w| ≤ 1/2^48 := by
  rw [sum,sum,add_sub_add_comm,← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans ((add_le_add (start_change hm hu hv hh ha hd)
    (Finset.abs_sum_le_sum_abs _ _)).trans ?_)
  have hvv := Finset.sum_le_sum (s:=Finset.range 10)
    (fun n hn => taylor_change hu hv hh hx he (hc n (Finset.mem_range.mp hn))
      (hk n (Finset.mem_range.mp hn)) (Finset.mem_range.mp hn))
  exact (add_le_add le_rfl hvv).trans (by norm_num)

def gain (U : ℂ) (a : ℝ) := 576*U.im^2*a

theorem gain_change (hu : ‖U‖ ≤ 1) (hv : ‖V‖ ≤ 1) (hh : ‖U-V‖ ≤ eps) (ha : |a| ≤ 8) :
    |gain U a-gain V a| ≤ 1/2^62 := by
  have hl : |U.im-V.im| ≤ eps := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans hh
  have he := product ((Complex.abs_im_le_norm _).trans hu) ((Complex.abs_im_le_norm _).trans hv)
    hl hl
  rw [gain,gain,← sub_mul,← mul_sub,abs_mul,abs_mul,sq,sq]
  have ht := mul_le_mul_of_nonneg_left he (abs_nonneg (576:ℝ))
  exact (mul_le_mul ht ha (abs_nonneg _)
    ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans ht)).trans (by norm_num [eps])

end
end VortexM2.Pollen
