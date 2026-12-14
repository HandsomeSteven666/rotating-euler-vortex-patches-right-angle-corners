import VortexM2.PanelData
import VortexM2.MellinEllipse
import VortexM2.NewtonBall

namespace VortexM2.TracePanel
open Set Finset RootGrid
noncomputable section

/-- At the actual roots, each DCT coefficient must meet its stated
outward budget. No estimate on the continuum is assumed here. -/
def Targets (v : List ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ j < v.length, |coeff v.length f j| ≤ (v.getD j 0 : ℝ) / 10^19

private theorem sum_targets (v : List ℕ) (b : ℕ → ℝ)
    (h : ∀ j < v.length, b j ≤ (v.getD j 0 : ℝ) / 10^19) :
    ∑ k ∈ range v.length, b k ≤ (v.sum : ℝ) / 10^19 := by
  induction v generalizing b with
  | nil => simp
  | cons a v ih =>
    have ht := ih (fun k => b (k+1)) (fun k hk => by
      simpa using h (k+1) (by simp [hk]))
    have hz : b 0 ≤ (a : ℝ)/10^19 := by simpa using h 0 (by simp)
    rw [List.length_cons,sum_range_succ',List.sum_cons,Nat.cast_add,add_div,add_comm]
    exact add_le_add hz ht

theorem Targets.bound {v : List ℕ} {f : ℝ → ℝ} (h : Targets v f)
    {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    |interp v.length f x| ≤ (v.sum : ℝ) / 10^19 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (sum_targets v (fun k => |coeff v.length f k * chebEval k x|) ?_)
  intro k hk
  dsimp only
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (chebEval_abs_le_one k hx.1 hx.2)).trans (h k hk)

def Extension (band : Set ℂ) (M : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ (joukowskiPull F) band ∧
    (∀ z ∈ band, ‖joukowskiPull F z‖ ≤ M) ∧
    (∀ y ∈ Icc (-1:ℝ) 1, (F (y:ℂ)).re = f y)

theorem interp_match {F : ℂ → ℂ} {f : ℝ → ℝ}
    (h : ∀ y ∈ Icc (-1:ℝ) 1, (F (y:ℂ)).re = f y) (n : ℕ) (x : ℝ) :
    interp n (fun y => (F (y:ℂ)).re) x = interp n f x := by
  unfold interp coeff
  simp_rw [fun j => h _ (node_mem n j)]

theorem fits_budget {p : Panel} (hp : fits p = true) :
    0 < p.coeffs.length ∧ (p.coeffs.sum : ℝ)/10^19 +
      8*p.majorant/2^p.coeffs.length ≤ residualCap := by
  simp only [fits,decide_eq_true_eq] at hp
  refine ⟨hp.2.1,?_⟩
  have ha : (p.coeffs.sum : ℝ)*2^p.coeffs.length + 8*p.majorant*10000000000000000000 ≤
      2400000 * (2:ℝ)^p.coeffs.length := by exact_mod_cast hp.2.2
  unfold residualCap
  rw [div_add_div _ _ (by norm_num) (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [ha]

def param (p : Panel) (t : ℝ) : ℝ :=
  (p.lo + (p.hi - (p.lo:ℝ)) * ((t+1)/2)) / 40

theorem one_panel {p : Panel} {f : ℝ → ℝ} (hp : fits p = true)
    (ha : Extension unitAnnulus p.majorant f) (hn : Targets p.coeffs f)
    {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : |f x| ≤ residualCap := by
  obtain ⟨F,hF,hM,hf⟩ := ha
  obtain ⟨hn',hb⟩ := fits_budget hp
  have he := analytic_error hF hM hn' hx
  rw [hf x hx,interp_match hf] at he
  have ht := (abs_add_le _ _).trans (add_le_add (hn.bound hx) he)
  rw [add_sub_cancel] at ht
  exact ht.trans hb

private theorem cover {a : ℕ} {ps : List Panel} {x : ℝ} (hc : check a ps = true)
    (hl : a < 40*x) (hr : 40*x ≤ 2600) :
    ∃ p ∈ ps, fits p = true ∧ ∃ t ∈ Icc (-1:ℝ) 1, param p t = x := by
  induction ps generalizing a with
  | nil =>
    simp only [check,beq_iff_eq] at hc
    subst a
    norm_num at hl
    linarith
  | cons p ps ih =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at hc
    rcases le_or_gt (40*x) (p.hi:ℝ) with h | h
    · rw [← hc.1.1] at hl
      have hd : 0 < (p.hi:ℝ) - p.lo := by linarith
      let t := (40*x - p.lo) / ((p.hi:ℝ) - p.lo)
      have h0 : 0 ≤ t := div_nonneg (by linarith) hd.le
      have h1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
      refine ⟨p,List.mem_cons_self,hc.1.2,2*t-1,⟨by linarith,by linarith⟩,?_⟩
      unfold param
      have hm : t * ((p.hi : ℝ) - p.lo) = 40*x - p.lo := div_mul_cancel₀ _ hd.ne'
      linarith only [hm]
    · obtain ⟨q,hq,hf,ht⟩ := ih hc.2 h
      exact ⟨q,List.mem_cons_of_mem _ hq,hf,ht⟩

theorem finite_bound {f : ℝ → ℝ}
    (hp : ∀ p ∈ panels, Extension unitAnnulus p.majorant (f ∘ param p) ∧
      Targets p.coeffs (f ∘ param p)) {x : ℝ} (hx : x ∈ Ioc (1:ℝ) 65) :
    |f x| ≤ residualCap := by
  obtain ⟨p,hp',hc,t,ht,rfl⟩ := cover (x:=x) certified.2
    (by norm_num; linarith [hx.1]) (by linarith [hx.2])
  exact one_panel hc (hp p hp').1 (hp p hp').2 ht

theorem endpoint_bound {f : ℝ → ℝ}
    (ha : Extension MellinEllipse.unitAnnulus 1000000 f) (hn : Targets ends f)
    {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : |f x| ≤ 4/10^12 := by
  obtain ⟨F,hF,hM,hf⟩ := ha
  have he := MellinEllipse.endpoint_error hF hM hx
  rw [hf x hx,interp_match hf, ← endpoint.1] at he
  have ht := (abs_add_le _ _).trans (add_le_add (hn.bound hx) he)
  rw [add_sub_cancel] at ht
  have hs : (ends.sum:ℝ) ≤ 30000000 := by exact_mod_cast endpoint.2
  refine ht.trans ?_
  linarith only [hs]

#print axioms finite_bound
#print axioms endpoint_bound
end
end VortexM2.TracePanel
