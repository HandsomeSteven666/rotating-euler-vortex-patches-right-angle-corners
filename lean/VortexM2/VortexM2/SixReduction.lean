import VortexM2.SixSpeed

open Set MeasureTheory Filter
namespace VortexM2.Six
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}


open Probe (Pinned continuous_pinned)

abbrev profiles := strip Arch.lo (Arch.hi roof)

theorem cone : Cone Arch.lo (Arch.hi roof) roof Arch.slope :=
  Arch.cone (by norm_num [roof])

theorem candidate :
    ∃ G ∈ profiles, Pinned 6 roof G ∧ 1/4 < speed 6 G ∧ ContinuousOn G (Icc 0 Real.pi) := by
  have hm : 1 ≤ 6 := by decide
  obtain ⟨G,hg,hf⟩ := fixed cone.toWalls (update_cont hm cone) (update_maps hm cone)
  have hs : Pinned 6 roof G := by
    intro d hd
    rcases Arch.alternative hm (by norm_num [roof]) (by norm_num [roof]) hg hf hd with h|⟨h,h'⟩
    · exact ⟨h.ge,fun _ => h⟩
    exact ⟨h'.le,fun hlt => (hlt.ne h).elim⟩
  have hq := fast cone hg (hs _ ⟨Real.pi_pos,le_rfl⟩).1
  have ht := Vertical.trans hm hg.2 (cone.cap hg) (fun _ hx => (interior_height cone hg hx).1) hq
  exact ⟨G,hg,hs,hq,continuous_pinned hm cone hg hs ht⟩

def Comparison : Prop := ∀ G ∈ profiles, ∀ d ∈ Ioc 0 Real.pi, G d = level →
  H 6 G Real.pi roof ≤ H 6 G d level

theorem six_of_comparison (hc : Comparison) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch 6 G Ω ∧ 1/4 < Ω := by
  obtain ⟨G,hg,hs,hq,ht⟩ := candidate
  have h0 : G 0 = 0 := le_antisymm ((hg.1.2 0).trans_eq cone.zero)
    ((cone.low 0).trans (hg.1.1 0))
  have he : Solves 6 G := by
    intro d hd
    rcases (interior_height cone hg hd).2.eq_or_lt with h|h
    · obtain ⟨x,hx,hxx⟩ := intermediate_value_Icc Real.pi_pos.le ht
        (show level ∈ Icc (G 0) (G Real.pi) from
          ⟨h0.trans_le level_pos.le,gap.le.trans (h.symm.trans_le (hg.2 hd.2))⟩)
      have hx' : x ∈ Ioc 0 Real.pi :=
        ⟨lt_of_le_of_ne hx.1 fun e => level_pos.ne (h0.symm.trans ((congrArg G e).trans hxx)),hx.2⟩
      have hu := (hs x hx').2 (hxx.trans_lt gap)
      rw [hxx] at hu
      refine le_antisymm ?_ (hs d hd).1
      rw [h]
      exact ((angle 6 cone hg roof_pos.le).2 ⟨hd.1.le,hd.2⟩ Arch.full_mem hd.2).trans
        ((hc G hg x hx' hxx).trans_eq hu)
    exact (hs d hd).2 h
  refine ⟨_,_,Arch.realize (by decide : 2 ≤ 6) cone
    ⟨Wedge.small*Real.pi,mul_pos Wedge.sp Real.pi_pos,fun _ hd => Barrier.linear Wedge.sp hd⟩
    hg he hq,?_⟩
  rw [speed,Band.flux_eq]
  exact hq

#print axioms candidate
#print axioms six_of_comparison

end
end VortexM2.Six
