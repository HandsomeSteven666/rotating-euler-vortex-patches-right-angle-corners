import VortexM2.FourthSpeed
import VortexM2.LiftReduce

open Set MeasureTheory Filter
namespace VortexM2.Fourth
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}


open Five (corr decay freq Side)

open Probe (Pinned continuous_pinned)

abbrev profiles := strip Arch.lo (Arch.hi roof)

theorem cone : Cone Arch.lo (Arch.hi roof) roof Arch.slope :=
  Arch.cone (by norm_num [roof])

theorem candidate :
    ∃ G ∈ profiles, Pinned 4 roof G ∧ 1/4 < speed 4 G ∧ ContinuousOn G (Icc 0 Real.pi) := by
  have hm : 1 ≤ 4 := by decide
  obtain ⟨G,hg,hf⟩ := fixed cone.toWalls (update_cont hm cone) (update_maps hm cone)
  have hs : Pinned 4 roof G := by
    intro d hd
    rcases Arch.alternative hm (by norm_num [roof]) (by norm_num [roof]) hg hf hd with h|⟨h,h'⟩
    · exact ⟨h.ge,fun _ => h⟩
    exact ⟨h'.le,fun hlt => (hlt.ne h).elim⟩
  have hq := fast cone hg (hs _ ⟨Real.pi_pos,le_rfl⟩).1
  have ht := Vertical.trans hm hg.2 (cone.cap hg) (fun _ hx => (interior_height cone hg hx).1) hq
  exact ⟨G,hg,hs,hq,continuous_pinned hm cone hg hs ht⟩

def Top : Prop :=
  ∀ G ∈ profiles, Pinned 4 roof G → 1/4 < speed 4 G →
    ContinuousOn G (Icc 0 Real.pi) → G Real.pi = roof → H 4 G Real.pi roof ≤ 0

theorem four_of_top (hc : Top) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch 4 G Ω ∧ 1/4 < Ω := by
  obtain ⟨G,hg,hs,hq,ht⟩ := candidate
  have he : Solves 4 G := by
    intro d hd
    rcases (interior_height cone hg hd).2.eq_or_lt with h|h
    · have hp := (interior_height cone hg ⟨Real.pi_pos,le_rfl⟩).2
      have hm := le_antisymm hp (h.symm.trans_le (hg.2 hd.2))
      refine le_antisymm ?_ (hs d hd).1
      rw [h]
      exact ((angle 4 cone hg (by norm_num [roof] : 0 ≤ roof)).2 ⟨hd.1.le,hd.2⟩
        Arch.full_mem hd.2).trans (hc G hg hs hq ht hm)
    exact (hs d hd).2 h
  refine ⟨_,_,Arch.realize (by decide : 2 ≤ 4) cone
    ⟨Wedge.small*Real.pi,mul_pos Wedge.sp Real.pi_pos,fun _ hd => Barrier.linear Wedge.sp hd⟩
    hg he hq,?_⟩
  rw [speed,Band.flux_eq]
  exact hq

/-- Every intermediate height has a zero of the residual on a graph meeting the cap. -/
theorem hit (hg : G ∈ profiles) (hs : Pinned 4 roof G) (ht : ContinuousOn G (Icc 0 Real.pi))
    (hM : G Real.pi = roof) (hx : x ∈ Ioo 0 roof) :
    ∃ d ∈ Ioc 0 Real.pi, G d = x ∧ H 4 G d x = 0 := by
  have h0 : G 0 = 0 := le_antisymm ((hg.1.2 0).trans_eq cone.zero)
    ((cone.low 0).trans (hg.1.1 0))
  obtain ⟨d,hd,he⟩ := intermediate_value_Icc Real.pi_pos.le ht
    (show x ∈ Icc (G 0) (G Real.pi) from ⟨h0.trans_le hx.1.le,hx.2.le.trans_eq hM.symm⟩)
  have hd' : d ∈ Ioc 0 Real.pi :=
    ⟨lt_of_le_of_ne hd.1 fun e => hx.1.ne (h0.symm.trans ((congrArg G e).trans he)),hd.2⟩
  exact ⟨d,hd',he,he ▸ (hs d hd').2 (he.trans_lt hx.2)⟩

def Comparison (ts : List ℝ) : Prop :=
  ∀ G ∈ profiles, G Real.pi = roof → (∀ t ∈ ts, H 4 G (cutHeight G t) t ≤ 0) →
    H 4 G Real.pi roof ≤ 0

theorem four_of_comparison {ts : List ℝ} (ht : ∀ t ∈ ts, t ∈ Ioo 0 roof)
    (hc : Comparison ts) : ∃ G Ω, CertifiedMfoldRightAnglePatch 4 G Ω ∧ 1/4 < Ω := by
  refine Lift.reduce (by decide : 2 ≤ 4) (by norm_num [roof]) (by norm_num [roof]) ht ?_
  intro G hg hh hp
  exact ⟨fast cone hg hp,fun he => hc G hg he hh⟩

#print axioms candidate
#print axioms four_of_comparison

end
end VortexM2.Fourth
