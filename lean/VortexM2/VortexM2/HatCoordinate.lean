import VortexM2.CandidateBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

open Set Filter Topology
namespace VortexM2
noncomputable section

/-- Compact coordinate of the manuscript. We only need continuity and a
preimage for each knot. No approximate inversion of a logarithm is used. -/
def hatCoord (d : ℝ) : ℝ := 2 * Real.arcsin (Real.sqrt (centerZ d)) / Real.pi

theorem hatCoord_zero : hatCoord 0 = 0 := by simp [hatCoord,centerZ]

theorem hatCoord_pi : hatCoord Real.pi = 1 := by
  have ha : centerArg Real.pi = 1 := by
    have h := centerArg_comp_square Real.pi
    rw [div_self Real.pi_pos.ne'] at h
    linarith
  rw [hatCoord,centerZ,if_neg Real.pi_pos.ne',ha,Real.log_one,sub_zero,inv_one,
    Real.sqrt_one,Real.arcsin_one]
  field_simp

theorem hatCoord_range (x : ℝ) : hatCoord x ∈ Icc (0:ℝ) 1 := by
  have h := Real.arcsin_le_arcsin (Real.sqrt_nonneg (centerZ x))
  rw [Real.arcsin_zero] at h
  exact ⟨div_nonneg (mul_nonneg (by norm_num) h) Real.pi_pos.le,
    (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.arcsin_le_pi_div_two (Real.sqrt (centerZ x))])⟩

theorem hatCoord_continuous : ContinuousOn hatCoord (Icc 0 Real.pi) := by
  have hc : ContinuousOn centerZ (Icc 0 Real.pi) := by
    intro d hd
    by_cases h : d = 0
    · subst d
      have h' : ContinuousWithinAt centerZ (Ioi 0) 0 := by
        unfold ContinuousWithinAt
        simpa only [show centerZ 0 = 0 by simp [centerZ]] using centerZ_tendsto_right
      exact (continuousWithinAt_Ioi_iff_Ici.mp h').mono fun _ ht => ht.1
    · have hd' : 0 < d := lt_of_le_of_ne hd.1 (Ne.symm h)
      have ha : Continuous centerA :=
        continuous_id.mul (continuous_const.sub (continuous_id.div_const _))
      have harg : Continuous centerArg := (continuous_const.mul ha).div_const _
      have hlog := harg.continuousAt.log (centerArg_pos hd' hd.2).ne'
      have hh : 1 - Real.log (centerArg d) ≠ 0 := by
        have hp := (centerZ_range hd' hd.2).1
        rw [centerZ, if_neg h] at hp
        exact (inv_pos.mp hp).ne'
      have hz : ContinuousAt (fun y => (1 - Real.log (centerArg y))⁻¹) d :=
        (continuousAt_const.sub hlog).inv₀ hh
      apply ContinuousAt.continuousWithinAt
      apply hz.congr
      filter_upwards [isOpen_compl_singleton.mem_nhds (show d ∈ ({0} : Set ℝ)ᶜ from h)] with y hy
      exact (if_neg (show y ≠ 0 from hy) : centerZ y = _).symm
  exact (continuousOn_const.mul
    (Real.continuous_arcsin.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn hc))).div_const _

theorem hatCoord_surj {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    ∃ d : PhaseInterval, hatCoord d = u := by
  have hi := intermediate_value_Icc Real.pi_pos.le hatCoord_continuous
  rw [hatCoord_zero,hatCoord_pi] at hi
  obtain ⟨x,hx,he⟩ := hi hu
  exact ⟨⟨x,hx⟩,he⟩

structure HatMesh where
  knot : ℕ → ℝ
  start : knot 0 = 0
  stop : knot 128 = 1
  inc : ∀ k < 128, knot k < knot (k+1)

namespace HatMesh
variable (g : HatMesh)

theorem mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ 128) : g.knot i ≤ g.knot j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (g.inc _ hj).le

theorem cover_level {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : n ≤ 128) (hn0 : 0 < n)
    (h : x ≤ g.knot n) : ∃ k < n, x ∈ Icc (g.knot k) (g.knot (k+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h' : g.knot n ≤ x
    · exact ⟨n,Nat.lt_succ_self _,h',h⟩
    have hp : 0 < n := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he, g.start] at h'
      exact h' hx
    obtain ⟨k,hk,hxk⟩ := ih (by omega) hp (le_of_not_ge h')
    exact ⟨k,by omega,hxk⟩

theorem cover (x : ℝ) : ∃ k < 128, hatCoord x ∈ Icc (g.knot k) (g.knot (k+1)) :=
  g.cover_level (hatCoord_range x).1 128 le_rfl (by decide) (by rw [g.stop]; exact (hatCoord_range x).2)

theorem knot_range (i : Fin 128) : g.knot (i.val+1) ∈ Icc (0:ℝ) 1 :=
  ⟨g.start ▸ g.mono (Nat.zero_le _) i.isLt, g.stop ▸ g.mono i.isLt le_rfl⟩

def point (i : Fin 128) : PhaseInterval := Classical.choose (hatCoord_surj (g.knot_range i))

theorem at_point (i : Fin 128) : hatCoord (g.point i) = g.knot (i.val+1) :=
  Classical.choose_spec (hatCoord_surj (g.knot_range i))

end HatMesh
#print axioms HatMesh.at_point
end
end VortexM2
