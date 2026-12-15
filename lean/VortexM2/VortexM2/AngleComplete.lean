import VortexM2.AngleContact
import VortexM2.LayerComplete

open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2.Angle
noncomputable section
variable {d t y s r a b v x u : ℝ} {z : ℂ} {n k j : ℕ}

open Sector Band Vertical Source
variable {m : ℕ} {G : ℝ → ℝ} {M : ℝ}

open Contact

def PairBounds (m : ℕ) (d : ℝ) : Prop :=
  (∃ n, Positive (Lower n m d)) ∧ (∃ n, Positive (Upper n m d))

def Pending (m : ℕ) : Prop :=
  ∀ u k, Record (mesh m) u k → (mesh m).scale < 10000 * right k →
    Cell.Row m u k ∨ Layer.TwoScores m (left (mesh m) u) (last (mesh m) k) ∨
    ∀ d ∈ Icc (left (mesh m) u) (last (mesh m) k), 1/10000 < d → PairBounds m d

theorem previous (h : Layer.Pending m) : Pending m := by
  intro u k hr he
  exact (h u k hr he).imp_right Or.inl

theorem contact (hm : 5 ≤ m) (hu : m ≤ 8) (e : Pending m) :
    Band.Contact m (Cell.bot m) (Cell.top m) := by
  have hs (d : ℝ) (hd : d ∈ Ioc 0 Real.pi) : Cell.Signs m d ∨ PairBounds m d := by
    rcases le_or_gt d (1/10000) with h|h
    · exact .inl (ContactArc.signs hm hu ⟨hd.1,h⟩)
    have hx : Real.exp (-20) ≤ 1/50000000 :=
      (Edge.inside (show Real.exp (-20) ∈ Cell.Tiny from ⟨Real.exp_pos _,le_rfl⟩)).2
    obtain ⟨u,k,hr,he⟩ := Contact.cover m (d := d) ⟨by linarith,hd.2⟩
    rcases e u k hr (ContactArc.after h he.2) with row|both|q
    · obtain ⟨ha,hc⟩ := Contact.ratio (Contact.verified m) hr
      exact .inl (Cell.covered (by omega) row ha (min_le_left _ _) hc hr.lo hr.hi he)
    · exact .inl (Layer.signs (by omega) hu hd (both d he h).1 (both d he h).2)
    exact .inr (q d he h)
  constructor
  · intro G hg d hd hx
    rw [hx]
    rcases hs d hd with h|⟨⟨n,lo⟩,_⟩
    · exact (h G hg).1
    exact low_rule (by omega) hu hd lo hg
  intro G hg d hd hx
  rw [hx]
  rcases hs d hd with h|⟨_,⟨n,up⟩⟩
  · exact (h G hg).2
  exact high_rule hd up hg hx

theorem existence (hm : 5 ≤ m) (hu : m ≤ 8) (e : Pending m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω := by
  apply Vertical.existence hm (L := Cell.bot m) (U := Cell.top m) (κ := 7/5)
  rw [capFor,if_pos hu]
  exact ⟨Cell.walls m,contact hm hu e,Wall.linear (Wall.bounds m)⟩

#print axioms existence

end
end VortexM2.Angle
