import VortexM2.BoundaryLogArcMargin

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

structure Retained (d s : ℝ) : Prop where
  phase : s ∈ Ioc 0 Real.pi
  start : pad d ≤ s
  center : pad d ≤ |s-d|

theorem before (hd : d ∈ Ioc 0 Real.pi) (hs : s ∈ Icc (pad d) (low d)) :
    Retained d s := by
  have ht := trim hd
  have hl := hs.2.trans ht.left.le
  refine ⟨⟨ht.first.trans_le hs.1,hl.trans hd.2⟩,hs.1,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  have h : s ≤ d-pad d := hs.2
  linarith only [h]

theorem after (hd : d ∈ Ioc 0 Real.pi) (hh : high d < top d)
    (hs : s ∈ Icc (high d) (top d)) : Retained d s := by
  have ht := trim hd
  have he : high d = d+pad d := min_eq_left
    (le_of_not_ge fun h => (min_eq_right h : high d = Real.pi).not_lt (hh.trans_le ht.phase))
  have hl := hs.1
  rw [he] at hl
  refine ⟨⟨hd.1.trans_le (ht.right.trans hs.1),hs.2.trans ht.phase⟩,?_,?_⟩
  · linarith only [hl,hd.1]
  exact (show pad d ≤ s-d by linarith only [hl]).trans (le_abs_self _)

theorem Retained.gaps (hs : Retained d s) (hd : d ∈ Ioc 0 Real.pi) :
    Away (pad d) s ∧ Away (pad d) (s-d) ∧ Away (pad d) (s+d) := by
  have hp := hs.phase
  have hm : pad d ≤ Real.pi := hs.start.trans hp.2
  refine ⟨⟨by rw [abs_of_pos hp.1];exact hs.start,?_⟩,
    ⟨hs.center,?_⟩,⟨?_,?_⟩⟩
  · rw [abs_of_pos hp.1]
    linarith only [hp.2,hm]
  · rw [abs_le]
    constructor <;> linarith only [hm,hp.1,hp.2,hd.1,hd.2]
  · rw [abs_of_pos (add_pos hp.1 hd.1)]
    linarith only [hs.start,hd.1]
  · rw [abs_of_pos (add_pos hp.1 hd.1)]
    have h := hs.center
    rcases le_total s d with ha | ha
    · rw [abs_of_nonpos (sub_nonpos.mpr ha)] at h
      linarith only [h,hd.2]
    rw [abs_of_nonneg (sub_nonneg.mpr ha)] at h
    linarith only [h,hp.2]

end
end VortexM2.BoundaryLog
