import VortexM2.SharpCount
import VortexM2.AngleComplete

open Set MeasureTheory Filter
namespace VortexM2.Sharp
open Sector Band Wedge Vertical Edge ContactArc
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

open Contact

/-- A cell meeting a new endpoint keeps the exterior part. -/
def Pending (m : ℕ) : Prop :=
  ∀ u k, Record (mesh m) u k → (mesh m).scale < divisor m * right k →
    ∀ d ∈ Icc (left (mesh m) u) (last (mesh m) k), 1/(divisor m:ℝ) < d →
      Cell.Row m u k ∨ (0 < Layer.score m d ∧ 0 < Cell.score m true d) ∨ Angle.PairBounds m d

theorem previous (e : Angle.Pending m) : Pending m := by
  intro u k hr _ d hd hh
  have h := (extends_old m).trans_lt hh
  rcases e u k hr (ContactArc.after h hd.2) with row|both|q
  · exact .inl row
  · exact .inr (.inl (both d hd h))
  exact .inr (.inr (q d hd h))

theorem contact (hm : 5 ≤ m) (hu : m ≤ 8) (e : Pending m) :
    Band.Contact m (Cell.bot m) (Cell.top m) := by
  have hs (d : ℝ) (hd : d ∈ Ioc 0 Real.pi) : Cell.Signs m d ∨ Angle.PairBounds m d := by
    rcases le_or_gt d (1/(divisor m:ℝ)) with h|h
    · exact .inl (Sharp.signs hm hu ⟨hd.1,h⟩)
    have hx : Real.exp (-20) ≤ 1/50000000 :=
      (Edge.inside (show Real.exp (-20) ∈ Cell.Tiny from ⟨Real.exp_pos _,le_rfl⟩)).2
    obtain ⟨u,k,hr,he⟩ := Contact.cover m (d := d) ⟨by linarith [extends_old m],hd.2⟩
    rcases e u k hr (Sharp.after h he.2) d he h with row|both|q
    · obtain ⟨ha,hc⟩ := Contact.ratio (Contact.verified m) hr
      exact .inl (Cell.covered (by omega) row ha (min_le_left _ _) hc hr.lo hr.hi he)
    · exact .inl (Layer.signs (by omega) hu hd both.1 both.2)
    exact .inr q
  constructor
  · intro G hg d hd hx
    rw [hx]
    rcases hs d hd with h|⟨⟨n,lo⟩,_⟩
    · exact (h G hg).1
    exact Angle.low_rule (by omega) hu hd lo hg
  intro G hg d hd hx
  rw [hx]
  rcases hs d hd with h|⟨_,⟨n,up⟩⟩
  · exact (h G hg).2
  exact Angle.high_rule hd up hg hx

theorem existence (hm : 5 ≤ m) (hu : m ≤ 8) (e : Pending m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω := by
  apply Vertical.existence hm (L := Cell.bot m) (U := Cell.top m) (κ := 7/5)
  rw [capFor,if_pos hu]
  exact ⟨Cell.walls m,contact hm hu e,Wall.linear (Wall.bounds m)⟩

#print axioms existence

end
end VortexM2.Sharp
