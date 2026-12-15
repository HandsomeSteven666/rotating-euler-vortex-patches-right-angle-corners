import VortexM2.LiftTop

open Set MeasureTheory Filter
namespace VortexM2.Lift
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


open Arch

/-- Only a family of monotone graphs and one-sided scalar comparisons
    remain. The graph need not be continuous at any tested height. -/
def Test (m : ℕ) (M : ℝ) (ts : List ℝ) : Prop :=
  ∀ G ∈ strip lo (hi M), (∀ t ∈ ts, H m G (cutHeight G t) t ≤ 0) →
    0 ≤ H m G Real.pi (G Real.pi) →
    1/4 < speed m G ∧ (G Real.pi = M → H m G Real.pi M ≤ 0)

theorem reduce {ts : List ℝ} (hm : 2 ≤ m) (hM : M ∈ Icc 1 6)
    (hbM : 2/(m:ℝ)*M ≤ 6/5) (ht : ∀ t ∈ ts, t ∈ Ioo 0 M) (hc : Test m M ts) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω := by
  have hm' : 1 ≤ m := by omega
  have e := Arch.cone hM
  obtain ⟨G,hg,hf⟩ := exists_raised (ts := ts) hm' e (fun t h => (ht t h).1)
  obtain ⟨hs,hp⟩ := hc G hg (fun t h => probes hm' hM hbM hg hf h (ht t h))
    (top_pos hm' hM hbM hg hf)
  have hv := Vertical.trans hm' hg.2 (e.cap hg) (fun _ hx => (interior_height e hg hx).1) hs
  have he : Solves m G := by
    intro d hd
    have hh := sides hm' hM hbM hg hd
    refine le_antisymm ?_ (recover hm' e hg hf (fun _ => hv) hd hh.1)
    rcases (interior_height e hg hd).2.eq_or_lt with h|h
    · have hπ := (interior_height e hg ⟨Real.pi_pos,le_rfl⟩).2
      have hmπ := le_antisymm hπ (h.symm.trans_le (hg.2 hd.2))
      rw [h]
      exact ((angle m e hg e.pos.le).2 ⟨hd.1.le,hd.2⟩ ⟨Real.pi_pos.le,le_rfl⟩ hd.2).trans
        (hp hmπ)
    exact subcap hg hf hd hh.2 h
  refine ⟨_,_,Arch.realize hm e
    ⟨Wedge.small*Real.pi,mul_pos Wedge.sp Real.pi_pos,fun _ hd => Barrier.linear Wedge.sp hd⟩
    hg he hs,?_⟩
  rw [speed,Band.flux_eq]
  exact hs

#print axioms reduce

end
end VortexM2.Lift
