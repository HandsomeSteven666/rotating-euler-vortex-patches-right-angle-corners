import VortexM2.ProbeFormula

open Set MeasureTheory Filter
namespace VortexM2.Probe
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

open Panels

def adjust (p : Node) := p.c + 2*(1195/1000)*(lo p.x/(1+lo p.x))

def vertex (flag : Bool) (p : Node) :=
  let z := Panels.lo (41/10-p.x)
  let b := adjust p
  let v := if flag then z/(z-1) else 1
  decide (0 ≤ p.x ∧ p.x < 41/10 ∧ 0 ≤ b ∧ b < N ∧ 0 ≤ lo p.x ∧ 1 < z ∧
    (1+Panels.hi p.x^2/(200855/10000))*v^2 ≤ lo b)

theorem exp3 : 200855/10000 ≤ Real.exp 3 := by
  have h := Arch.exp_bounds (arg := 3) (l := 200855/10000) (h := 21)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa using h.1

theorem ratio_bound (flag : Bool) (_hy : y < roof) (ha : Real.exp y ≤ a)
    (hz : 1 < z) (he : z ≤ Real.exp (roof-y)) :
    Probe.ratio flag y ≤ (1+a^2/(200855/10000)) * (multiplier flag z)^2 := by
  have hp : 0 < multiplier flag (Real.exp (roof-y)) :=
    zero_lt_one.trans_le (mult_bounds flag (hz.trans_le he)).1
  have hv : multiplier flag (Real.exp (roof-y)) ≤ multiplier flag z := by
    cases flag
    · exact le_rfl
    simp only [multiplier,if_true]
    rw [div_le_div_iff₀ (sub_pos.mpr (hz.trans_le he)) (sub_pos.mpr hz)]
    linarith only [he]
  unfold Probe.ratio
  refine mul_le_mul (add_le_add_left ?_ _) (pow_le_pow_left₀ hp.le hv 2)
    (sq_nonneg _) (by positivity)
  rw [div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le ha 2) exp3 (by norm_num) (sq_nonneg _)

theorem apply_log (flag : Bool) (hy : y < roof) (ha : 0 ≤ a) (he : a ≤ Real.exp y)
    (hx : Probe.ratio flag y ≤ Real.exp (c+2*(1195/1000)*(a/(1+a)))) :
    Probe.price flag y ≤ c := by
  have hlog := (Real.log_le_iff_le_exp (zero_lt_one.trans_le (ratio_low flag hy))).mpr hx
  have hf : a/(1+a) ≤ Real.exp y/(1+Real.exp y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [he]
  rw [log_id flag hy]
  have hmul := mul_le_mul shifts.1 hf (div_nonneg ha (by positivity))
    ((by norm_num : (0:ℝ) ≤ 1195/1000).trans shifts.1)
  linarith only [hlog,hmul]

theorem vertex_ok {flag : Bool} {p : Node} (h : vertex flag p = true) :
    (p.x:ℝ) ∈ Ico 0 roof ∧ Probe.price flag p.x ≤ p.c := by
  simp only [vertex,decide_eq_true_eq] at h
  obtain ⟨hx,hr,hb,hb',hl,hz,he⟩ := h
  have hn : (41:ℚ)/10 < N := by decide +kernel
  have hi := Panels.sound hx (hr.trans hn)
  have hv := Panels.sound (sub_nonneg.mpr hr.le) (show 41/10-p.x < N by linarith)
  have hq := Panels.sound hb hb'
  have hzr : 1 < (Panels.lo (41/10-p.x):ℝ) := by exact_mod_cast hz
  have hr' : (p.x:ℝ) < roof := by simpa [roof] using (Rat.cast_lt (K := ℝ)).mpr hr
  have hu : (Panels.lo (41/10-p.x):ℝ) ≤ Real.exp (roof-p.x) := by
    simpa [roof] using hv.1
  have he' : (1+(Panels.hi p.x:ℝ)^2/(200855/10000)) * (multiplier flag (Panels.lo (41/10-p.x)))^2 ≤
      (lo (adjust p):ℝ) := by
    have hj := (Rat.cast_le (K := ℝ)).mpr he
    cases flag <;> simp only [Bool.false_eq_true,if_false,if_true,multiplier] at hj ⊢ <;>
      push_cast at hj <;> exact hj
  refine ⟨⟨by exact_mod_cast hx,hr'⟩,?_⟩
  have hl' : 0 ≤ (lo p.x:ℝ) := by exact_mod_cast hl
  apply apply_log flag hr' hl' hi.1
  have hf := (ratio_bound flag hr' hi.2 hzr hu).trans (he'.trans hq.1)
  unfold adjust at hf
  push_cast at hf
  exact hf

end
end VortexM2.Probe
