import VortexM2.EdgeMajor
import VortexM2.EdgeRemaining

open Set MeasureTheory Filter
namespace VortexM2.Edge
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem adjust (hm : 5 ≤ m) (hu : m ≤ 8) (hg : G ∈ Cell.band m) (ht : 0 < t) :
    4*Real.pi*((t-height m t)*flux m G) ≤ 168/100*t^2 := by
  have h := Flow.all_profiles hm hu hg
  have hb := Vertical.rate_pos (by omega : 1 ≤ m)
  have hh : t-height m t ≤ t^2/5 := by
    rw [height,weight,neg_mul]
    linarith only [(hb_linear_gap_bounds hb ht).2,
      mul_le_mul_of_nonneg_right (Tip.rate hm) (sq_nonneg t)]
  have hi := mul_le_mul hh h.2 h.1.le (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le,
    mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (sq_nonneg t)]

theorem above (hm : 5 ≤ m) (hu : m ≤ 8) (hg : G ∈ Cell.band m) (hd : d ∈ Zone)
    (ht : largeT d t) : H m G d t < 0 := by
  obtain ⟨hi,he⟩ := Wedge.balance (small_phase hd) hg.2 ((Cell.walls m).cap hg) m t
  obtain ⟨hj,hj'⟩ := negative hd ht
  have hp := lt_of_le_of_lt (integral_mono_ae hi hj (by
    have hn : ∀ᵐ y ∂heightMeasure (8/5), y ≠ t := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hn,ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc 0 (8/5)) measurableSet_Ioc] with y hy hy'
    exact majorant hm hg hd ht hy' hy)) hj'
  rw [he] at hp
  apply neg_of_mul_neg_right _ (show 0 ≤ 4*Real.pi by positivity)
  linarith only [hp,adjust hm hu hg (bounds hd ht).1,sq_nonneg t]

/-- The two actual endpoint signs. No enclosure of a diagonal integral is needed. -/
theorem signs (hm : 5 ≤ m) (hu : m ≤ 8) (hd : d ∈ Zone) : Cell.Signs m d := by
  intro G hg
  obtain ⟨hl,hr⟩ := targets m hd
  exact ⟨below hm hu hg hd hl,above hm hu hg hd hr⟩

theorem wall_contact (hm : 5 ≤ m) (hu : m ≤ 8) (e : Pending m) :
    Band.Contact m (Cell.bot m) (Cell.top m) := by
  have hs (d : ℝ) (hd : d ∈ Ioc 0 Real.pi) : Cell.Signs m d := by
    rcases le_or_gt d (1/50000000) with h|h
    · exact signs hm hu ⟨hd.1,h⟩
    have hx : Real.exp (-20) ≤ 1/50000000 :=
      (inside (show Real.exp (-20) ∈ Cell.Tiny from ⟨Real.exp_pos _,le_rfl⟩)).2
    obtain ⟨u,k,hr,he⟩ := Contact.cover m (d := d) ⟨hx.trans h.le,hd.2⟩
    obtain ⟨ha,hc⟩ := Contact.ratio (Contact.verified m) hr
    exact Cell.covered (by omega) (e u k hr (after h he.2)) ha (min_le_left _ _) hc hr.lo hr.hi he
  exact ⟨fun G hg d hd hx => by rw [hx]; exact (hs d hd G hg).1,
    fun G hg d hd hx => by rw [hx]; exact (hs d hd G hg).2⟩

theorem closed (hm : 5 ≤ m) (hu : m ≤ 8) (e : Pending m) :
    Vertical.Walls m (Cell.bot m) (Cell.top m) (capFor m) (7/5) := by
  rw [capFor,if_pos hu]
  exact ⟨Cell.walls m,wall_contact hm hu e,Wall.linear (Wall.bounds m)⟩

theorem existence (hm : 5 ≤ m) (hu : m ≤ 8) (e : Pending m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω :=
  Vertical.existence hm (closed hm hu e)

theorem from_all_rows (hm : 5 ≤ m) (hu : m ≤ 8) (e : Cell.Cells m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω :=
  existence hm hu (from_full e)

#print axioms above
#print axioms signs
#print axioms existence

end
end VortexM2.Edge
