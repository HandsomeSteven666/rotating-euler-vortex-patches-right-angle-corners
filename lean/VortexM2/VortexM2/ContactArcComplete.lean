import VortexM2.ContactArcMargin
import VortexM2.ContactArcRemaining

open Set MeasureTheory Filter
namespace VortexM2.ContactArc
open Sector Band Wedge Vertical
noncomputable section
variable {m : ℕ} {d r t x v y z a b : ℝ} {G : ℝ → ℝ}

theorem above_arc (hm : 5 ≤ m) (hu : m ≤ 8) (hg : G ∈ Cell.band m) (hd : d ∈ Arc.Inner)
    (ht : Tall m d t) : H m G d t < 0 := by
  obtain ⟨hi,he⟩ := Wedge.balance (Arc.phase hd) hg.2 ((Cell.walls m).cap hg) m t
  obtain ⟨hj,hj'⟩ := full_integral hd ht
  have hp := le_trans (integral_mono_ae hi hj (by
    have hn : ∀ᵐ y ∂heightMeasure (8/5), y ≠ t := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hn,ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc 0 (8/5)) measurableSet_Ioc] with y hy hy'
    exact above_bound hm hg hd ht hy' hy)) hj'
  rw [he] at hp
  apply neg_of_mul_neg_right _ (show 0 ≤ 4*Real.pi by positivity)
  linarith only [hp,strict_margin hm hu hg hd ht,sq_nonneg d]

/-- The two actual endpoint signs. No enclosure of a diagonal integral is needed. -/
theorem signs (hm : 5 ≤ m) (hu : m ≤ 8) (hd : d ∈ Arc.Inner) : Cell.Signs m d := by
  intro G hg
  obtain ⟨hl,hr⟩ := heights m hd
  exact ⟨below_arc hm hu hg hd hl,above_arc hm hu hg hd hr⟩

theorem wall_contact (hm : 5 ≤ m) (hu : m ≤ 8) (e : Pending m) :
    Band.Contact m (Cell.bot m) (Cell.top m) := by
  have hs (d : ℝ) (hd : d ∈ Ioc 0 Real.pi) : Cell.Signs m d := by
    rcases le_or_gt d (1/10000) with h|h
    · exact signs hm hu ⟨hd.1,h⟩
    have hx : Real.exp (-20) ≤ 1/50000000 :=
      (Edge.inside (show Real.exp (-20) ∈ Cell.Tiny from ⟨Real.exp_pos _,le_rfl⟩)).2
    have hx' : Real.exp (-20) ≤ d := by linarith
    obtain ⟨u,k,hr,he⟩ := Contact.cover m (d := d) ⟨hx',hd.2⟩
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

#print axioms above_arc
#print axioms signs
#print axioms existence

end
end VortexM2.ContactArc
