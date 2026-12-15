import VortexM2.AtlasInverse

open Set MeasureTheory Filter
namespace VortexM2.Atlas
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly val add mul mul_val sum_val)
open Density (mass pack mass_add mass_mul mass_pos pack_add pack_mul decode)
variable {A H : Poly} {X Z V T U Y P Q D : ℂ} {f g : ℂ → ℂ} {c h ξ : ℝ} {i j k : ℕ}

variable {G : ℝ → ℝ} {M : ℝ}

def graph (A : Poly) (Z : ℂ) := complexCenterA Z * Disk.q A (complexCenterZ Z)

theorem graph_holo (A : Poly) (h : Region c Z) : AnalyticAt ℂ (graph A) Z := by
  have ha : AnalyticAt ℂ complexCenterA Z := by
    unfold complexCenterA
    simp only [div_eq_mul_inv]
    exact analyticAt_id.mul (analyticAt_const.sub (analyticAt_id.mul analyticAt_const))
  have hb : AnalyticAt ℂ complexCenterArg Z := by
    unfold complexCenterArg
    simp only [div_eq_mul_inv]
    exact (analyticAt_const.mul ha).mul analyticAt_const
  have hz : AnalyticAt ℂ complexCenterZ Z :=
    (analyticAt_const.sub ((analyticAt_clog h.control.1).comp hb)).inv h.control.2.1
  exact ha.mul ((Disk.q_holo A _).comp hz)

theorem graph_real (hg : Frame (Hol.source A) G M) (hc : c ∈ Ioc 0 Real.pi) :
    graph A c = (G c:ℂ) := by
  have he : complexCenterZ c = (centerZ c:ℂ) := by
    rw [complexCenterZ,centerZ,if_neg hc.1.ne',complexCenterArg_real,
      ← Complex.ofReal_log (arg_pos hc).le]
    push_cast
    rfl
  rw [graph,complexCenterA_real,he,Disk.q_real,hg.graph c hc,Hol.source]
  push_cast
  rfl

theorem graph_close (ht : test A = true) (hg : Frame (Hol.source A) G M) (h : Region c Z) :
    ‖graph A Z - G c‖ ≤ c/6 := by
  obtain ⟨hu,hv⟩ := control ht _ (zmem h.phase) _ h.control.2.2
  have hc := h.phase.1
  have ha : ‖complexCenterA Z-centerA c‖ ≤ c/16 := by
    have he := h.close
    have hh := a_bound h.phase (he.trans (by linarith only [hc]))
    exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _) (fac_bounds h.phase).2).trans he)
  have hb : ‖(centerA c:ℂ)‖ ≤ c := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (base_bounds h.phase).1]
    exact (base_bounds h.phase).2
  rw [hg.graph c h.phase,Complex.ofReal_mul,Hol.source,← Disk.q_real,graph,
    show complexCenterA Z*Disk.q A (complexCenterZ Z)-centerA c*Disk.q A (centerZ c) =
      (complexCenterA Z-centerA c)*Disk.q A (complexCenterZ Z) +
      centerA c*(Disk.q A (complexCenterZ Z)-Disk.q A (centerZ c)) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have he : ‖Disk.q A (complexCenterZ Z)-Disk.q A (centerZ c)‖ ≤ 1/24 := by
    linarith only [hv,h.control.2.2]
  exact (add_le_add (mul_le_mul ha hu (norm_nonneg _) (by positivity))
    (mul_le_mul hb he (norm_nonneg _) hc.le)).trans_eq (by ring)

theorem graph_bound (ht : test A = true) (hg : Frame (Hol.source A) G M)
    (hc : c ∈ Ioc 0 Real.pi) : G c ≤ 2*c := by
  have hu := (control ht _ (zmem hc) (centerZ c) (by simp)).1
  rw [Disk.q_real,Complex.norm_real,Real.norm_eq_abs] at hu
  rw [hg.graph c hc,Hol.source]
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu)
    (base_bounds hc).1.le).trans (by linarith only [(base_bounds hc).2])

end
end VortexM2.Atlas
