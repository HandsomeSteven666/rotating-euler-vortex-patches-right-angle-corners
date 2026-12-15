import VortexM2.LayerDominates

open Set MeasureTheory Filter
namespace VortexM2.Layer
open Sector Band Vertical Source
noncomputable section
variable {m : ℕ} {d t y r s x z a b u v p q g c : ℝ} {G : ℝ → ℝ}

open Contact

/-- The two layer scores only need to hold beyond the analytic interval.
Each row can independently use the old mixed or derivative certificate. -/
def TwoScores (m : ℕ) (a c : ℝ) : Prop :=
  ∀ d ∈ Icc a c, 1/10000 < d → 0 < score m d ∧ 0 < Cell.score m true d

def Pending (m : ℕ) : Prop :=
  ∀ u k, Record (mesh m) u k → (mesh m).scale < 10000 * right k →
    Cell.Row m u k ∨ TwoScores m (left (mesh m) u) (last (mesh m) k)

theorem previous (h : ContactArc.Pending m) : Pending m :=
  fun u k hr he => .inl (h u k hr he)

theorem of_windows (ha : 0 < a)
    (hl : Cell.Window (score m) a c) (hh : Cell.Window (Cell.score m true) a c) :
    TwoScores m a c := by
  intro d hd _
  exact ⟨Cell.window_ok ha hl d hd,Cell.window_ok ha hh d hd⟩

theorem wall_contact (hm : 5 ≤ m) (hu : m ≤ 8) (e : Pending m) :
    Band.Contact m (Cell.bot m) (Cell.top m) := by
  have hs (d : ℝ) (hd : d ∈ Ioc 0 Real.pi) : Cell.Signs m d := by
    rcases le_or_gt d (1/10000) with h|h
    · exact ContactArc.signs hm hu ⟨hd.1,h⟩
    have hx : Real.exp (-20) ≤ 1/50000000 :=
      (Edge.inside (show Real.exp (-20) ∈ Cell.Tiny from ⟨Real.exp_pos _,le_rfl⟩)).2
    have hx' : Real.exp (-20) ≤ d := by linarith
    obtain ⟨u,k,hr,he⟩ := Contact.cover m (d := d) ⟨hx',hd.2⟩
    obtain ⟨ha,hc⟩ := Contact.ratio (Contact.verified m) hr
    rcases e u k hr (ContactArc.after h he.2) with old|layers
    · exact Cell.covered (by omega) old ha (min_le_left _ _) hc hr.lo hr.hi he
    obtain ⟨hl,hh⟩ := layers d he h
    exact signs (by omega) hu hd hl hh
  exact ⟨fun G hg d hd hx => by rw [hx]; exact (hs d hd G hg).1,
    fun G hg d hd hx => by rw [hx]; exact (hs d hd G hg).2⟩

theorem closed (hm : 5 ≤ m) (hu : m ≤ 8) (e : Pending m) :
    Vertical.Walls m (Cell.bot m) (Cell.top m) (capFor m) (7/5) := by
  rw [capFor,if_pos hu]
  exact ⟨Cell.walls m,wall_contact hm hu e,Wall.linear (Wall.bounds m)⟩

theorem existence (hm : 5 ≤ m) (hu : m ≤ 8) (e : Pending m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω :=
  Vertical.existence hm (closed hm hu e)

#print axioms improves
#print axioms bottom
#print axioms existence

end
end VortexM2.Layer
