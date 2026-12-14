import VortexM2.BandStep
import VortexM2.MfoldScalar

/-! Contact testing only at actual contacts. If the monotone envelopes are
formed from nonmonotone walls, the sign can be propagated from the touching
raw wall. No assumption about the output of a root solver is required. -/
open Set
namespace VortexM2.Band
open Sector
noncomputable section

variable {L U G : ℝ → ℝ} {M κ d : ℝ} {m : ℕ}

def Solves (m : ℕ) (G : ℝ → ℝ) :=
  ∀ d ∈ Ioc (0:ℝ) Real.pi, H m G d (G d) = 0

structure Contact (m : ℕ) (L U : ℝ → ℝ) : Prop where
  lower : ∀ G ∈ strip L U, ∀ d ∈ Ioc 0 Real.pi, G d = L d → 0 < H m G d (G d)
  upper : ∀ G ∈ strip L U, ∀ d ∈ Ioc 0 Real.pi, G d = U d → H m G d (G d) < 0

theorem contact_transfer (w : Cone L U M κ) {l u : ℝ → ℝ}
    (hl : ∀ s ∈ Ioc 0 Real.pi, l s ≤ L s) (hu : ∀ s ∈ Ioc 0 Real.pi, U s ≤ u s)
    (ha : ∀ d ∈ Ioc 0 Real.pi, ∃ s ∈ Ioc 0 d, l s = L d)
    (hb : ∀ d ∈ Ioc 0 Real.pi, ∃ s ∈ Icc d Real.pi, u s = U d)
    (hlo : ∀ G ∈ strip L U, ∀ s ∈ Ioc 0 Real.pi, G s = l s → 0 < H m G s (G s))
    (hhi : ∀ G ∈ strip L U, ∀ s ∈ Ioc 0 Real.pi, G s = u s → H m G s (G s) < 0) :
    Contact m L U := by
  constructor
  · intro G hg d hd he
    obtain ⟨s,hs,hs'⟩ := ha d hd
    have hx : s ∈ Ioc 0 Real.pi := ⟨hs.1,hs.2.trans hd.2⟩
    have ht := (interior_height w hg hd).1
    have eq := le_antisymm (hg.2 hs.2) ((he.trans hs'.symm).trans_le ((hl s hx).trans (hg.1.1 s)))
    have hp := hlo G hg s hx (eq.trans (he.trans hs'.symm))
    rw [eq] at hp
    exact hp.trans_le ((angle m w hg ht.le).2 ⟨hx.1.le,hx.2⟩ ⟨hd.1.le,hd.2⟩ hs.2)
  · intro G hg d hd he
    obtain ⟨s,hs,hs'⟩ := hb d hd
    have hx : s ∈ Ioc 0 Real.pi := ⟨hd.1.trans_le hs.1,hs.2⟩
    have ht := (interior_height w hg hd).1
    have eq := le_antisymm (((hg.1.2 s).trans (hu s hx)).trans_eq (hs'.trans he.symm)) (hg.2 hs.1)
    have hp := hhi G hg s hx (eq.trans (he.trans hs'.symm))
    rw [eq] at hp
    exact ((angle m w hg ht.le).2 ⟨hd.1.le,hd.2⟩ ⟨hx.1.le,hx.2⟩ hs.1).trans_lt hp

theorem contact_point (w : Cone L U M κ) (hc : Contact m L U)
    (hg : G ∈ strip L U) (hf : update m M L U G = G) (hd : d ∈ Ioc 0 Real.pi) :
    H m G d (G d) = 0 := by
  have hp := (interior_height w hg hd).1
  have he := congrFun hf d
  have hx : (clampPhase d:ℝ) = d := congrArg Subtype.val (clampPhase_at_interval ⟨d,hd.1.le,hd.2⟩)
  simp only [update,clipped,hx,if_neg hd.1.ne',step,scaled] at he
  rcases lt_trichotomy (H m G d (G d)) 0 with h|h|h
  · have hl := lt_of_le_of_ne (hg.1.1 d) (fun hh => not_le.mpr (hc.lower G hg d hd hh.symm) h.le)
    have hneg := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (Real.exp_pos (2/(m:ℝ)*G d)) h) (positive m M)
    exact False.elim ((ne_of_lt (lt_of_le_of_lt (min_le_right _ _)
      (max_lt hl (max_lt hp (add_lt_of_neg_right _ hneg))))) he)
  · exact h
  · have hu := lt_of_le_of_ne (hg.1.2 d) (fun hh => not_le.mpr (hc.upper G hg d hd hh) h.le)
    have hpos := div_pos (mul_pos (Real.exp_pos (2/(m:ℝ)*G d)) h) (positive m M)
    exact False.elim ((ne_of_gt (lt_min hu (lt_max_of_lt_right
      (lt_max_of_lt_right (lt_add_of_pos_right _ hpos))))) he)

theorem solve (hm : 1 ≤ m) (w : Cone L U M κ) (hc : Contact m L U) :
    ∃ G ∈ strip L U, Solves m G ∧ ∀ d ∈ Ioc 0 Real.pi, L d < G d ∧ G d < U d := by
  obtain ⟨G,hg,hf⟩ := fixed w.toWalls (update_cont hm w) (update_maps hm w)
  have hs : Solves m G := fun _ hd => contact_point w hc hg hf hd
  refine ⟨G,hg,hs,fun d hd => ⟨?_,?_⟩⟩
  · exact lt_of_le_of_ne (hg.1.1 d) fun he => (hc.lower G hg d hd he.symm).ne (hs d hd).symm
  · exact lt_of_le_of_ne (hg.1.2 d) fun he => (hc.upper G hg d hd he).ne (hs d hd)

#print axioms solve
#print axioms contact_transfer
end
end VortexM2.Band
