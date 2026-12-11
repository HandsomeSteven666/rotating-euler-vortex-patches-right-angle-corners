import VortexM2.RegularSourceNeighborhood

open Set Metric
namespace VortexM2

noncomputable def panelJoukowski (m h : ℝ) (w : ℂ) : ℂ :=
  (m:ℂ)+(h:ℂ)*(w+w⁻¹)/2

theorem panelJoukowski_analyticAt {m h : ℝ} {w : ℂ} (hw : w≠0) :
    AnalyticAt ℂ (panelJoukowski m h) w := by
  unfold panelJoukowski
  simp only [div_eq_mul_inv]
  exact analyticAt_const.add
    ((analyticAt_const.mul (analyticAt_id.add (analyticAt_id.inv hw))).mul analyticAt_const)

theorem panelJoukowski_distance {m h : ℝ} (hh : 0≤h) {w : ℂ}
    (hw1 : (1/2:ℝ)≤‖w‖) (hw2 : ‖w‖≤2) :
    dist (panelJoukowski m h w) (m:ℂ) ≤ 2*h := by
  have hi : ‖w‖⁻¹≤2 := (inv_le_iff_one_le_mul₀ (by linarith : 0<‖w‖)).2 (by linarith)
  have hsum : ‖w+w⁻¹‖≤4 := (norm_add_le _ _).trans (by rw [norm_inv]; linarith)
  unfold panelJoukowski
  rw [dist_eq_norm,add_sub_cancel_left,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hh,Complex.norm_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left hsum hh]

theorem firstRegularTrace_annulus_exists {L t Gpd m : ℝ}
    (hL : L∈Icc (1:ℝ) (6/5)) (hm : m∈Ioo (1:ℝ) 2) :
    let d := Real.pi*Real.exp (1-L)
    ∃ h>0, ∃ M, Icc (m-h) (m+h)⊆Icc (1:ℝ) 2 ∧
      AnalyticOnNhd ℂ (complexRegTrace d t Gpd ∘ panelJoukowski m h)
        (closedBall (0:ℂ) 2 \ ball (0:ℂ) (1/2)) ∧
      ∀ w∈closedBall (0:ℂ) 2 \ ball (0:ℂ) (1/2),
        ‖complexRegTrace d t Gpd (panelJoukowski m h w)‖≤M := by
  intro d
  obtain ⟨δ,hδ,M,ha,hM⟩ := firstTrace_uniform_analytic_neighborhood (t:=t) (Gpd:=Gpd) hL
  let h := min (δ/2) (min (m-1) (2-m))
  have hpos : 0<h := lt_min (by positivity) (lt_min (sub_pos.mpr hm.1) (sub_pos.mpr hm.2))
  have hδh : 2*h≤δ := by have hh := min_le_left (δ/2) (min (m-1) (2-m)); dsimp [h]; linarith
  have h₁ : h≤m-1 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : h≤2-m := (min_le_right _ _).trans (min_le_right _ _)
  have hball (w : ℂ) (hw : w∈closedBall (0:ℂ) 2 \ ball (0:ℂ) (1/2)) :
      panelJoukowski m h w∈cthickening δ (Complex.ofReal '' Icc (1:ℝ) 2) := by
    apply closedBall_subset_cthickening (show (m:ℂ)∈Complex.ofReal '' Icc (1:ℝ) 2 from
      ⟨m,⟨hm.1.le,hm.2.le⟩,rfl⟩) δ
    apply (panelJoukowski_distance hpos.le _ _).trans hδh
    · simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hw.2
    · simpa only [Metric.mem_closedBall,dist_zero_right] using hw.1
  refine ⟨h,hpos,M,?_,?_,fun w hw => hM _ (hball w hw)⟩
  · intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · intro w hw
    have hw0 : w≠0 := by intro he; exact hw.2 (he.symm ▸ mem_ball_self (by norm_num))
    exact (ha _ (hball w hw)).comp (panelJoukowski_analyticAt hw0)

#print axioms firstRegularTrace_annulus_exists
end VortexM2
