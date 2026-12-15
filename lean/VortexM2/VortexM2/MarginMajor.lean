import VortexM2.MarginLines

open Set MeasureTheory
namespace VortexM2.Margin
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ} {m r : ℕ} {T : Op} {F : ℝ → ℝ} {Z : ℝ}

open Gram

def major (s : ℝ) := 8/7 * |num s| * rise s * drop s
def upper (s t : ℝ) := 8/7 * max |num s| |num t| * rise t * drop s

theorem major_pos (hs : 0 ≤ s) : 0 ≤ major s := by
  unfold major rise drop cap line
  positivity

theorem major_cont {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    IntervalIntegrable major volume a b := by
  have h : ContinuousOn major (Icc a b) := by
    have hx : ∀ x ∈ Icc a b, x + 1/4 ≠ 0 :=
      fun _ h => (add_pos_of_nonneg_of_pos (ha.trans h.1) (by norm_num)).ne'
    have hc : ContinuousOn (fun x : ℝ => x + 1/4) (Icc a b) :=
      continuousOn_id.add continuousOn_const
    exact ((continuousOn_const.mul (show Continuous num by unfold num; fun_prop).abs.continuousOn).mul
      (continuousOn_id.div hc hx)).mul
        ((show Continuous cap by unfold cap line; fun_prop).continuousOn.div hc hx)
  exact h.intervalIntegrable_of_Icc hb

theorem major_le {a b : ℝ} (ha : 0 ≤ a) (hx : s ∈ Icc a b) :
    major s ≤ upper a b := by
  have hs := ha.trans hx.1
  have hb := hs.trans hx.2
  have hn : |num s| ≤ max |num a| |num b| := by
    apply abs_le.mpr
    have h1 := num_mono ha hx.1
    have h2 := num_mono hs hx.2
    constructor
    · linarith only [h1,neg_le_abs (num a),le_max_left |num a| |num b|]
    exact h2.trans ((le_abs_self _).trans (le_max_right _ _))
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 8/7))
    (rise_mono hs hx.2) (by unfold rise; positivity) (by positivity))
    (drop_anti ha hx.1) (by unfold drop cap line; positivity) (by unfold rise; positivity)

theorem major_upper (hs : s ∈ Ioc 0 Real.pi) : |toll Solo.ratio s| ≤ major s := by
  have hh := hs.1
  have hl : 0 ≤ cap s := by unfold cap line; positivity
  change |num s / (11 * (s+1/4)^2) * (4 * Real.pi * Low.den s)| ≤ _
  rw [abs_mul,abs_div,abs_of_pos (show (0:ℝ)<11*(s+1/4)^2 by positivity),
    abs_of_pos (mul_pos (by positivity) (Low.den_pos hs))]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left pi (by norm_num : (0:ℝ) ≤ 4))
    (cap_le hs) (Low.den_pos hs).le (by norm_num)
  refine (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ |num s| / (11*(s+1/4)^2))).trans_eq ?_
  unfold major rise drop
  field_simp
  ring

end
end VortexM2.Margin
