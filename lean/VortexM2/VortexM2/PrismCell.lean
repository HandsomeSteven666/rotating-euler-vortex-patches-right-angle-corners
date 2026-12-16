import VortexM2.PrismValue
import VortexM2.PrismRadius

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Ridge (prec Box Frame Enclosed pp)
local notation "R" => (prec:ℝ)
variable {D S : Box} {i j l h : ℕ} {c q : ℝ}

def kernel (m : ℕ) (F : ℝ → ℝ) := Exchange.logPair F (Exchange.cut m)

theorem Order.square (h : Order m F) (hi : i ∈ Ico 2 128) (hj : j ∈ Ico 2 128)
    (hs : s ∈ piece i) (ht : t ∈ piece j) :
    kernel m F s t ∈ Icc (loVal (low m i j)) (hiVal (high m i j)) := by
  have hd := h.cell hi hs
  have hg := h.cell hj ht
  have ha := (ready h.small hi).1
  have hb := (ready h.small hj).1
  rw [kernel,pair_identity]
  exact limits (lower_pos _ _ (clip_pos _)) (upper_limit hd hg ha hb (clip_limit m))
    (product_bounds hd hg (by omega) (by omega) (radius m))

theorem Order.meas (h : Order m F) (s : ℝ) : Measurable (kernel m F s) := by
  have hf := h.hf.meas
  unfold kernel Exchange.logPair kernelDminus kernelDplus
  fun_prop

theorem locate (hs : s ∈ Ioc 0 Real.pi) : ∃ i ∈ Ico 2 128, s ∈ piece i := by
  have hv (j : ℕ) (hj : 2 ≤ j) (hu : s ≤ point j) :
      ∃ i ∈ Ico 2 j, s ∈ piece i := by
    induction j, hj using Nat.le_induction with
    | base => rw [first] at hu; exact (hs.1.not_le hu).elim
    | succ j hj ih =>
      rcases le_or_gt s (point j) with he|he
      · obtain ⟨i,hi,hv⟩ := ih he
        exact ⟨i,⟨hi.1,lt_trans hi.2 (by omega)⟩,hv⟩
      exact ⟨j,⟨hj,by omega⟩,⟨he,hu⟩⟩
  exact hv _ (by decide) (hs.2.trans_eq last.symm)

end
end VortexM2.Prism
