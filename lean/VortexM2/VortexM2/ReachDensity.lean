import VortexM2.ReachSheet

open Set MeasureTheory Filter
namespace VortexM2.Reach
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v w ρ R : ℝ} {U : ℂ}

variable {Z X Y : ℂ}
theorem sheet_bound (h : Tube d s Z) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3)
    (ha : 1/2^300 ≤ d/2^100) (hx : Away (room d s) (s+x)) (hs : Away (room d s) s)
    (hy : t ∈ Icc 0 Real.pi) (k : ℕ) (hu : ‖U‖ ≤ 1) :
    AnalyticAt ℂ (sheet A m k U x t) Z ∧ ‖sheet A m k U x t Z‖ ≤ 2^19 := by
  have hs' : Away (room d s) (s+0) := by rwa [add_zero]
  obtain ⟨h1,ha1⟩ := h.arg_safe ht hg hm ha hx hy k
  obtain ⟨h2,ha2⟩ := h.arg_safe ht hg hm ha hs' ⟨le_rfl,Real.pi_pos.le⟩ k
  refine ⟨sheet_holo h h1 h2 U,?_⟩
  have hr := baseRadius_size h ht hg hm.1
  have hc := turn_size hm.1 k
    (show -6 ≤ Z.im+(0:ℂ).re by rw [Complex.zero_re];linarith only [(abs_le.mp h.depth).1])
  have hb : ‖1-U‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one];linarith only [hu])
  unfold sheet
  dsimp only
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul ((1-U)*_),norm_mul (1-U)]
  refine (add_le_add
    (mul_le_mul (norm_sub_le _ _) (norm_sub_le _ _) (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity))).trans ?_
  rw [norm_pow,norm_pow,norm_mul]
  calc
    _ ≤ ((9:ℝ)^2+(1*27)^2)*(320+320) + 2*27*(9+27) := by gcongr
    _ ≤ _ := by norm_num

theorem fibre_bound (h : Tube d s Z) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi)
    (ha : 1/2^300 ≤ d/2^100) (k : ℕ) :
    AnalyticAt ℂ (fibre A m k d (F d)) Z ∧ ‖fibre A m k d (F d) Z‖ ≤ 2^20 := by
  obtain ⟨hs,hn,hp⟩ := phase_room hd h.site
  have hy : F d ∈ Icc 0 Real.pi := ⟨(hg.cap d hd).1,Atlas.graph_pi ht hg hd⟩
  have hu := motion_le m d hy.1
  have hv : ‖conj (mfoldPolarPoint m d (F d))‖ ≤ 1 := by rwa [Complex.norm_conj]
  rw [sub_eq_add_neg] at hn
  obtain ⟨h1,h2⟩ := sheet_bound h ht hg hm ha hp hs hy k hu
  obtain ⟨h3,h4⟩ := sheet_bound h ht hg hm ha hn hs hy k hv
  exact ⟨h1.add h3,(norm_add_le _ _).trans ((add_le_add h2 h4).trans (by norm_num))⟩

theorem analyticDensity_bound (h : Tube d s Z) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi)
    (ha : 1/2^300 ≤ d/2^100) :
    AnalyticAt ℂ (analyticDensity A m d (F d)) Z ∧
    ‖analyticDensity A m d (F d) Z‖ ≤ 2^24/d^2 := by
  have hl := fibre_bound h ht hg hm hd ha
  refine ⟨analyticAt_const.mul (Finset.analyticAt_sum (Finset.range m) (fun k _ => (hl k).1)),?_⟩
  have hu : (m:ℝ) ≤ 3 := by exact_mod_cast hm.2
  have hp := hd.1
  rw [analyticDensity,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.range m)
    (fun k _ => (hl k).2)) (by positivity)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,div_mul_eq_mul_div,← mul_assoc,← sq]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2)
      (by positivity : (0:ℝ) ≤ 2^20)).trans (by norm_num)) (sq_nonneg _)

theorem at_real (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hd : d ∈ Ioc 0 Real.pi) (ha : 1/2^300 ≤ d/2^100) (hx : Retained d x) :
    (analyticDensity A m d (F d) x).re = shortDensity m F d x := by
  have h₀ : BoundaryLog.Lens d x x := by
    refine ⟨hx,?_⟩
    rw [sub_self,norm_zero,mul_zero]
    exact (trim hd).first.le.trans hx.space
  exact analyticDensity_real h₀ ht hg hm hd ha hx.phase

end
end VortexM2.Reach
