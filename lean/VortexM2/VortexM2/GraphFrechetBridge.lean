import VortexM2.ResidualContinuity
open Set Filter MeasureTheory
open scoped Topology
namespace VortexM2

theorem weightedGraph_fderivWithin_of_evaluated_lines
    (F : WeightedBanach → WeightedBanach) (D : WeightedBanach → WeightedBanach →L[ℝ] WeightedBanach)
    {s : Set WeightedBanach} (hs : Convex ℝ s) {x : WeightedBanach} (hx : x∈s)
    (hD : ∀ ε>0, ∃ δ>0, ∀ y∈s, ‖y-x‖<δ → ‖D y-D x‖<ε)
    (hline : ∀ y∈s, ∀ z∈s, ∀ d : PhaseInterval, ∀ t∈Icc (0:ℝ) 1,
      HasDerivWithinAt (fun r : ℝ => (F (y+r • (z-y))).1 d)
        ((D (y+t • (z-y)) (z-y)).1 d) (Icc 0 1) t) :
    HasFDerivWithinAt F (D x) s x := by
  rw [HasFDerivWithinAt,hasFDerivAtFilter_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := hD ε hε
  have hB : ∀ᶠ z in 𝓝[s] x, dist z x<δ :=
    (show Metric.ball x δ∈𝓝 x from Metric.ball_mem_nhds x hδ) |> fun h =>
      Filter.Eventually.filter_mono nhdsWithin_le_nhds h
  filter_upwards [self_mem_nhdsWithin,hB] with z hz hd
  let k := z-x
  let p := fun t : ℝ => x+t • k
  have hnear : ‖k‖<δ := by simpa only [k,dist_eq_norm] using hd
  have hps (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : p t∈s := by
    have hh := hs hx hz (show 0≤1-t by linarith [ht.2]) ht.1 (by ring : 1-t+t=1)
    convert hh using 1
    dsimp only [p,k]
    module
  have hpn (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : dist (p t) x<δ := by
    rw [dist_eq_norm]
    dsimp only [p]
    rw [add_sub_cancel_left]
    refine (norm_smul_le t k).trans_lt ?_
    rw [Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hnear
  change ‖(F z-F x-D x k).1‖ ≤ ε*‖k‖
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro d
  let Q := fun t : ℝ => (F (p t)).1 d - (F x).1 d-t*((D x k).1 d)
  let Q' := fun t : ℝ => (D (p t) k).1 d-(D x k).1 d
  have hq (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivWithinAt Q (Q' t) (Icc 0 1) t := by
    have hlin := ((hasDerivAt_id t).mul_const ((D x k).1 d)).hasDerivWithinAt (s:=Icc (0:ℝ) 1)
    simp only [id,one_mul] at hlin
    exact ((hline x hx z hz d t ht).sub_const _).sub hlin
  have hqn (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖Q' t‖≤ε*‖k‖ := by
    have hh := (hclose (p t) (hps t ht) (by simpa only [dist_eq_norm] using hpn t ht)).le
    change ‖((D (p t)-D x) k).1 d‖ ≤ _
    exact (ContinuousMap.norm_coe_le_norm _ d).trans
      (((D (p t)-D x).le_opNorm k).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))
  have hfinal := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hq hqn (convex_Icc 0 1)
    (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num)
  have hQz : Q 0=0 := by simp [Q,p]
  have hQo : Q 1=(F z-F x-D x k).1 d := by
    change (F (x+(1:ℝ) • k)).1 d-(F x).1 d-1*(D x k).1 d=_
    simp only [one_smul,one_mul]
    rw [show x+k=z by dsimp only [k]; abel]
    rfl
  simpa only [hQz,hQo,sub_zero,norm_one,mul_one] using hfinal

def newCenter_domain : Set WeightedBanach := {x | ‖x‖≤radius}

theorem newCenter_domain_convex : Convex ℝ newCenter_domain := by
  change Convex ℝ {x : WeightedBanach | ‖x‖≤radius}
  convert (convex_closedBall (0:WeightedBanach) radius) using 1

noncomputable def newCenter_residualExtension (x : WeightedBanach) : WeightedBanach :=
  if hx : ‖x‖≤radius then newCenter_residualGraph x hx else 0

noncomputable def newCenter_derivativeExtension (x : WeightedBanach) : WeightedBanach →L[ℝ] WeightedBanach :=
  if hx : ‖x‖≤radius then newCenter_derivativeCandidate x hx else 0

theorem newCenter_evaluated_line (y : WeightedBanach) (hy : y∈newCenter_domain)
    (z : WeightedBanach) (hz : z∈newCenter_domain) (d : PhaseInterval)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun r : ℝ => (newCenter_residualExtension (y+r • (z-y))).1 d)
      ((newCenter_derivativeExtension (y+t • (z-y)) (z-y)).1 d) (Icc 0 1) t := by
  let k := z-y
  let p := fun t : ℝ => y+t • k
  have hm (r : ℝ) (hr : r∈Icc (0:ℝ) 1) : ‖p r‖≤radius := by
    have hh := newCenter_domain_convex hy hz (show 0≤1-r by linarith [hr.2]) hr.1 (by ring : 1-r+r=1)
    change p r∈newCenter_domain
    convert hh using 1
    dsimp only [p,k]
    module
  by_cases hd : 0<(d:ℝ)
  · let g := fun q : ℝ => normalizedResidual (clampedCandidate newCoefficients)
        (weightedBanachEquiv (p t+q • k)) d
    have hbase : HasDerivAt g ((newCenter_derivativeCandidate (p t) (hm t ht) k).1 d) 0 :=
      newCenter_derivativeCandidate_evaluated (p t) k d (hm t ht) hd
    have hi : HasDerivAt (fun r : ℝ => r-t) 1 t :=
      (hasDerivAt_id t).sub_const t
    have hbase' : HasDerivAt g ((newCenter_derivativeCandidate (p t) (hm t ht) k).1 d) ((fun r : ℝ => r-t) t) := by
      simpa only [sub_self] using hbase
    have hh := (hbase'.comp (h:=fun r : ℝ => r-t) t hi).hasDerivWithinAt (s:=Icc (0:ℝ) 1)
    simp only [mul_one] at hh
    have hdp : (newCenter_derivativeExtension (p t) k).1 d =
        (newCenter_derivativeCandidate (p t) (hm t ht) k).1 d := by
      rw [newCenter_derivativeExtension,dif_pos (hm t ht)]
    change HasDerivWithinAt (fun r => (newCenter_residualExtension (p r)).1 d)
      ((newCenter_derivativeExtension (p t) k).1 d) _ _
    rw [hdp]
    have heq (r : ℝ) (hr : r∈Icc (0:ℝ) 1) :
        (newCenter_residualExtension (p r)).1 d = (g ∘ fun r => r-t) r := by
      change (newCenter_residualExtension (p r)).1 d = g (r-t)
      rw [newCenter_residualExtension,dif_pos (hm r hr),newCenter_residualGraph_apply _ _ _ hd]
      have he : p t+(r-t) • k=p r := by dsimp only [p]; module
      dsimp only [g]
      rw [he]
    exact hh.congr heq (heq t ht)
  · have hh : d=zeroPhase := Subtype.ext (le_antisymm (le_of_not_gt hd) d.2.1)
    subst d
    have hz0 (w : WeightedBanach) : w.1 zeroPhase=0 := w.2
    simp only [hz0]
    exact (hasDerivAt_const (x:=t) (0:ℝ)).hasDerivWithinAt

theorem newCenter_fderivWithin_of_norm_continuity (x : WeightedBanach) (hx : x∈newCenter_domain)
    (hD : ∀ ε>0, ∃ δ>0, ∀ y∈newCenter_domain, ‖y-x‖<δ →
      ‖newCenter_derivativeExtension y-newCenter_derivativeExtension x‖<ε) :
    HasFDerivWithinAt newCenter_residualExtension (newCenter_derivativeExtension x) newCenter_domain x :=
  weightedGraph_fderivWithin_of_evaluated_lines _ _ newCenter_domain_convex hx hD newCenter_evaluated_line

#print axioms weightedGraph_fderivWithin_of_evaluated_lines
#print axioms newCenter_fderivWithin_of_norm_continuity
end VortexM2
