import VortexM2.SmoothedBoundaryBridge
import VortexM2.LogSingular

open Set MeasureTheory Filter
namespace VortexM2

theorem expPolar_sub_ne_of_angle {t d y s : ℝ}
    (hlo : -(2*Real.pi) < s-d) (hhi : s-d < 2*Real.pi) (hne : s-d ≠ 0) :
    expPolar t d - expPolar y s ≠ 0 := by
  have hco : Real.cos (s-d) < 1 := lt_of_le_of_ne (Real.cos_le_one _) (by
    intro h
    exact hne ((Real.cos_eq_one_iff_of_lt_of_lt hlo hhi).1 h))
  have hN : 0 < kernelN (s-d) (t-y) := by
    unfold kernelN
    exact sub_pos.mpr (hco.trans_le (Real.one_le_cosh _))
  intro he
  have h := norm_sq_expPolar_sub t d y s
  rw [he,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] at h
  exact (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) hN).ne' h.symm

theorem initial_direct_boundary_log_integrable {d t : ℝ} (hd : d∈Ioo (0:ℝ) Real.pi) :
    IntervalIntegrable (fun s => Real.log ‖expPolar (t/2) (d/2) -
      expPolar (initialNewtonProfile s/2) (s/2)‖) volume 0 Real.pi := by
  let G := initialNewtonProfile
  let L := fun s => Real.log ‖expPolar (t/2) (d/2)-expPolar (G s/2) (s/2)‖
  have hzero : ‖(0:WeightedBanach)‖ ≤ radius := by simp [radius]
  have g := newCenter_goodProfile 0 hzero
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=Real.pi)).bddAbove_image
    g.continuous.norm.continuousOn
  let N := |t|+|M|+1
  have hn : 0 ≤ N := by dsimp [N]; positivity
  let B := 2*|Real.log 2|+N+Real.log (Real.cosh N+1)+|Real.log (2/Real.pi^2)|
  have hi : IntervalIntegrable (fun s => B+2*|Real.log (s-d)|) volume 0 Real.pi :=
    (continuous_const.intervalIntegrable _ _).add ((log_shift_intervalIntegrable d 0 Real.pi).abs.const_mul 2)
  have hG : Continuous G := g.continuous
  have hm : Measurable L := by
    apply Real.measurable_log.comp
    have hc : Continuous (fun s => expPolar (G s/2) (s/2)) := by
      unfold expPolar
      exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((hG.div_const _).neg))).mul
        (polarUnit_continuous.comp (continuous_id.div_const _))
    exact (continuous_const.sub hc).norm.measurable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le] at hi ⊢
  apply hi.mono' hm.aestronglyMeasurable
  have hne : ∀ᵐ s ∂(volume.restrict (Ioc (0:ℝ) Real.pi)), s ≠ d := ae_restrict_of_ae (by
    rw [ae_iff]
    simp)
  filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioc,hne] with s hs hsd
  have hGs : |G s| ≤ |M| := by
    have hh := hM ⟨s,⟨hs.1.le,hs.2⟩,rfl⟩
    change ‖G s‖ ≤ M at hh
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (le_abs_self _)
  have hπ : |s/2-d/2| ≤ Real.pi := abs_le.mpr ⟨by linarith [hs.1,hd.2,Real.pi_pos],
    by linarith [hs.2,hd.1,Real.pi_pos]⟩
  have hne' : s/2-d/2 ≠ 0 := by intro h; exact hsd (by linarith)
  have hcap : |t/2-G s/2| ≤ N := by
    have hh := abs_sub (t/2) (G s/2)
    rw [abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    dsimp [N]
    linarith [abs_nonneg t,abs_nonneg M]
  have hpos : 0 < kernelN (s/2-d/2) (t/2-G s/2) :=
    (mul_pos (by positivity : 0<2/Real.pi^2) (sq_pos_of_ne_zero hne')).trans_le
      (kernelN_angular_minorant hπ)
  have hlog := log_kernelN_abs_bound hne' hπ hn hcap
  have ha : |t/2+G s/2| ≤ N := by
    have hh := abs_add (t/2) (G s/2)
    rw [abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
    dsimp [N]
    linarith [abs_nonneg t,abs_nonneg M]
  rw [show s/2-d/2=(s-d)/2 by ring,Real.log_div (sub_ne_zero.mpr hsd)
    (by norm_num : (2:ℝ)≠0)] at hlog
  have hsmall := abs_sub (Real.log (s-d)) (Real.log 2)
  change ‖L s‖ ≤ B+2*|Real.log (s-d)|
  rw [Real.norm_eq_abs]
  unfold L
  rw [log_norm_expPolar_sub _ _ _ _ hpos,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have htri := (abs_add (Real.log 2-(t/2+G s/2)) (Real.log (kernelN (s/2-d/2) (t/2-G s/2)))).trans
    (add_le_add_right (abs_sub (Real.log 2) (t/2+G s/2)) _)
  rw [show s/2-d/2=(s-d)/2 by ring] at htri
  rw [show s/2-d/2=(s-d)/2 by ring]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
  refine htri.trans ?_
  calc
    _ ≤ |Real.log 2|+N+
        (Real.log (Real.cosh N+1)+|Real.log (2/Real.pi^2)|+
          2*(|Real.log (s-d)|+|Real.log 2|)) := by linarith only [ha,hlog,hsmall]
    _ ≤ (B+2*|Real.log (s-d)|)*2 := by
      have hc : 0 ≤ Real.log (Real.cosh N+1) :=
        Real.log_nonneg (by linarith [Real.one_le_cosh N])
      dsimp only [B]
      apply sub_nonneg.mp
      have hsum : 0 ≤ |Real.log 2|+N+Real.log (Real.cosh N+1)+
          |Real.log (2/Real.pi^2)|+2*|Real.log (s-d)| := by positivity
      convert hsum using 1
      ring


#print axioms initial_direct_boundary_log_integrable
end VortexM2
