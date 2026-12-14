import VortexM2.CertifiedMesh
import VortexM2.WoodburyOperator

open Set Filter MeasureTheory
namespace VortexM2.FiniteCert
open HatMesh
noncomputable section

def phaseOf (u : ℝ) : PhaseInterval :=
  if h : u ∈ Icc (0:ℝ) 1 then Classical.choose (hatCoord_surj h) else zeroPhase

theorem phaseOf_eq {u : ℝ} (h : u ∈ Icc (0:ℝ) 1) : hatCoord (phaseOf u) = u := by
  rw [phaseOf,dif_pos h]
  exact Classical.choose_spec (hatCoord_surj h)

/-- On a right half-hat we run from right to left so that the weight is
always 2t. Each half is normalized to unit mass. -/
def side (g : HatMesh) (k : ℕ) (reverse : Bool) (t : ℝ) : ℝ :=
  let s := if reverse then 1-t else t
  (1-s)*g.knot k + s*g.knot (k+1)

def halfAvg (g : HatMesh) (k : ℕ) (rev : Bool) (f : WeightedBanach) : ℝ :=
  ∫ t in (0:ℝ)..1, 2*t * f.1 (phaseOf (side g k rev t))

def OnCell (g : HatMesh) (f : WeightedBanach) (k : ℕ) (B : ℝ) : Prop :=
  ∀ x : PhaseInterval, hatCoord x ∈ Icc (g.knot k) (g.knot (k+1)) → |f.1 x| ≤ B

theorem side_mem (g : HatMesh) {k : ℕ} (hk : k < 128) (rev : Bool) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) :
    hatCoord (phaseOf (side g k rev t)) ∈ Icc (g.knot k) (g.knot (k+1)) := by
  let s := if rev then 1-t else t
  have hs : s ∈ Icc (0:ℝ) 1 := by
    dsimp [s]; split
    · exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
    · exact ht
  have hh : side g k rev t ∈ Icc (g.knot k) (g.knot (k+1)) := by
    change (1-s)*g.knot k + s*g.knot (k+1) ∈ _
    have hh := (g.inc k hk).le
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hh hs.1],
      by linarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hs.2)]⟩
  rw [phaseOf_eq]
  · exact hh
  · exact ⟨g.start.symm.le.trans ((g.mono (Nat.zero_le k) hk.le).trans hh.1),
      hh.2.trans ((g.mono hk le_rfl).trans g.stop.le)⟩

theorem halfAvg_le {g : HatMesh} {k : ℕ} (hk : k < 128) (rev : Bool) {f : WeightedBanach}
    {B : ℝ} (hb : 0 ≤ B) (hf : OnCell g f k B) : |halfAvg g k rev f| ≤ B := by
  have hu : (∫ t in (0:ℝ)..1, 2*t * B) = B := by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_id]
    ring
  have hc : Continuous (fun t : ℝ => 2*t * B) :=
    (continuous_const.mul continuous_id).mul continuous_const
  rw [halfAvg,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t => 2*t * B) ?_
    (hc.intervalIntegrable _ _)).trans_eq ((congrArg abs hu).trans (abs_of_nonneg hb))
  rw [uIoc_of_le (zero_le_one' ℝ)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht.1.le)]
  exact mul_le_mul_of_nonneg_left (hf _ (side_mem g hk rev (Ioc_subset_Icc_self ht)))
    (mul_nonneg (by norm_num) ht.1.le)

variable {d : Data} {w : Array ℤ} (g : Grid d w)

def width (w : Array ℤ) (i : ℕ) : ℝ := (w.getD i 0 : ℝ)
def avg (f : WeightedBanach) (i : Idx) : ℝ :=
  (width w i.val * halfAvg g.mesh i.val false f +
   width w (i.val+1) * halfAvg g.mesh (i.val+1) true f) /
   (width w i.val + width w (i.val+1))

theorem avg_le {f : WeightedBanach} {B : ℕ → ℝ}
    (h0 : ∀ k < 128, 0 ≤ B k) (hf : ∀ k < 128, OnCell g.mesh f k (B k)) (i : Idx) :
    |avg g f i| ≤ (width w i * B i + width w (i.val+1) * B (i.val+1)) /
      (width w i + width w (i.val+1)) := by
  have hp : 0 < width w i := by unfold width; exact_mod_cast (g.at_cell i.isLt).1
  have hr : 0 ≤ width w (i.val+1) := by unfold width; exact_mod_cast (g.at_cell i.isLt).2.1
  have ht := add_pos_of_pos_of_nonneg hp hr
  rw [avg,abs_div,abs_of_pos ht]
  apply div_le_div_of_nonneg_right _ ht.le
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_nonneg hr]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (halfAvg_le i.isLt false (h0 _ i.isLt) (hf _ i.isLt)) hp.le) ?_
  by_cases h : i.val+1 < 128
  · exact mul_le_mul_of_nonneg_left (halfAvg_le h true (h0 _ h) (hf _ h)) hr
  · have he : width w (i.val+1) = 0 := by simp [width,Array.getD,g.len,h]
    rw [he,zero_mul,zero_mul]

theorem avg_norm (f : WeightedBanach) (i : Idx) : |avg g f i| ≤ ‖f‖ := by
  have hf (k : ℕ) (_ : k < 128) : OnCell g.mesh f k ‖f‖ := by
    intro x _
    rw [← Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm _ _
  refine (avg_le g (B := fun _ => ‖f‖) (fun _ _ => norm_nonneg _) hf i).trans_eq ?_
  have hp : 0 < width w i := by unfold width; exact_mod_cast (g.at_cell i.isLt).1
  have hr : 0 ≤ width w (i.val+1) := by unfold width; exact_mod_cast (g.at_cell i.isLt).2.1
  rw [← add_mul,mul_div_cancel_left₀ _ (add_pos_of_pos_of_nonneg hp hr).ne']

theorem avg_weighted {f : WeightedBanach} {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ k < 128, OnCell g.mesh f k (height d k * B)) (i : Idx) :
    |avg g f i| ≤ weight d i * B := by
  refine (avg_le g (fun k hk => mul_nonneg (g.height_le hk).1 hb) hf i).trans ?_
  have hp : 0 < width w i := by unfold width; exact_mod_cast (g.at_cell i.isLt).1
  have hr : 0 ≤ width w (i.val+1) := by unfold width; exact_mod_cast (g.at_cell i.isLt).2.1
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg hp hr)).mpr
  obtain ⟨_,_,_,_,_,_,hh,_⟩ := g.at_cell i.isLt
  have ht : width w i * (d.envelope.getD i 0 : ℝ) +
      width w (i.val+1) * d.envelope.getD (i.val+1) 0 ≤
      (width w i + width w (i.val+1)) * d.weights.getD i 0 := by
    unfold width; exact_mod_cast hh
  unfold height weight
  linarith only [mul_le_mul_of_nonneg_right ht hb]

#print axioms avg_norm
#print axioms avg_weighted
end
end VortexM2.FiniteCert
