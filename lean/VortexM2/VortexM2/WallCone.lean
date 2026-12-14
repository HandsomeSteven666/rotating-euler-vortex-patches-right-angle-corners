import VortexM2.WallShape

open Set
namespace VortexM2.Wall
noncomputable section
variable {w : Pair} {d : ℝ}

theorem qfrac (hd : 0 ≤ d) {r : ℝ} (h : d ≤ (1-r)*(2*Real.pi)) :
    r*d ≤ centerA d := by
  have hu := (div_le_iff₀ (by positivity : (0:ℝ) < 2*Real.pi)).mpr h
  unfold centerA
  nlinarith

theorem zrange (hd : d ∈ Icc 0 Real.pi) : centerZ d ∈ Icc 0 1 := by
  rcases hd.1.eq_or_lt with h|h
  · simp [← h,centerZ]
  exact ⟨(centerZ_range h hd.2).1.le,(centerZ_range h hd.2).2⟩

theorem cone_raw (hw : Bounds w) (hd : d ∈ Icc 0 Real.pi) :
    d/4 ≤ base w.low d - bump w d ∧
    base w.low d - bump w d ≤ base w.high d + bump w d ∧
    base w.high d + bump w d ≤ (7/5)*d := by
  have hz := zrange hd
  have hq := qrange hd
  have hd0 := hd.1
  have ha : 0 ≤ centerA d := by linarith [hq.1]
  have he := mul_le_mul_of_nonneg_left (hw.low _ hz) ha
  have hb : 0 ≤ bump w d := div_nonneg (le_min hd0 (by linarith [hw.range.1])) (by norm_num)
  have hb' : bump w d ≤ d/5 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  unfold base
  refine ⟨?_,by linarith [mul_le_mul_of_nonneg_left (hw.order _ hz) ha],?_⟩
  · rcases le_total d (1/100) with h|h
    · linarith [qfrac hd0 (r := 9/10) (by linarith [Real.pi_gt_three])]
    have hb'' : bump w d ≤ 1/5000 := by
      unfold bump
      linarith [(min_le_right d (cut w)).trans hw.range.2]
    linarith [hq.1]
  · linarith [mul_le_mul_of_nonneg_left (hw.high _ hz) ha,hq.2]

theorem cone_low (hw : Bounds w) (hd : d ∈ Ioc 0 Real.pi) : d/4 ≤ L w d := by
  rw [evalL w ⟨hd.1.le,hd.2⟩]
  exact (cone_raw hw ⟨hd.1.le,hd.2⟩).1

theorem cap_top (hw : Bounds w) : U w Real.pi < 38/25 := by
  have hp := Real.pi_pos
  have ha : centerA Real.pi = Real.pi/2 := by unfold centerA; field_simp; ring
  have hz : centerZ Real.pi = 1 := by
    rw [centerZ,if_neg hp.ne',centerArg,ha,show 2*(Real.pi/2)/Real.pi = 1 by field_simp]
    simp
  rw [evalU w ⟨hp.le,le_rfl⟩,base,hz,ha,bump]
  linarith only [mul_le_mul_of_nonneg_left hw.cap hp.le,Real.pi_lt_d2,
    (min_le_right Real.pi (cut w)).trans hw.range.2]

theorem cone (hw : Bounds w) : Band.Cone (L w) (U w) (8/5) (7/5) := by
  have hm := mono hw
  have cap (x : ℝ) : U w x ≤ 8/5 := by
    have he : U w x = U w (clampPhase x) := (evalU w (clampPhase x).2).symm
    exact he.trans_le ((hm.2 (clampPhase x).2.2).trans (by linarith [cap_top hw]))
  refine ⟨⟨by norm_num,hm.1,hm.2,?_,cap,?_⟩,by norm_num,?_,?_,?_⟩
  · intro x
    exact (div_nonneg (clampPhase x).2.1 (by norm_num : (0:ℝ) ≤ 4)).trans
      (cone_raw hw (clampPhase x).2).1
  · intro x
    exact (cone_raw hw (clampPhase x).2).2.1
  · intro x hx
    rw [evalU w ⟨hx.1.le,hx.2⟩]
    exact (cone_raw hw ⟨hx.1.le,hx.2⟩).2.2
  · rw [evalU w ⟨le_rfl,Real.pi_pos.le⟩,base,bump,min_eq_left (by linarith [hw.range.1])]
    simp [centerA]
  · intro x hx
    exact (div_pos hx.1 (by norm_num)).trans_le (cone_low hw hx)

theorem linear (hw : Bounds w) : ∃ c > 0, ∀ d ∈ Ioc 0 Real.pi, c*d ≤ L w d :=
  ⟨1/4,by norm_num,fun d hd => (show 1/4*d = d/4 by ring).trans_le (cone_low hw hd)⟩

#print axioms cone
end
end VortexM2.Wall
