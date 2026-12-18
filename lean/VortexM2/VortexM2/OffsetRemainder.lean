import VortexM2.OffsetPath

open Set MeasureTheory Filter
namespace VortexM2.Offset
noncomputable section
open Sector Exchange
variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ} {F P C : ℝ → ℝ}

open Margin (w)

def baseLog (m : ℕ) (F : ℝ → ℝ) (s : ℝ) :=
  Real.log (max (kernelN s (F s)) (Clip.limit (cut m)))

def remainder (m : ℕ) (F P : ℝ → ℝ) (s t : ℝ) :=
  changeWeight m F P s t * (2*baseLog m F s-logPair F (cut m) s t)

theorem on_diagonal (m : ℕ) (F P : ℝ → ℝ) (s : ℝ) :
    remainder m F P s s = 0 := by rw [remainder,Exchange.diagonal,zero_mul]

theorem pair_shift (h : Prism.Order m F) (hs : s ∈ Ioc 0 Real.pi)
    (ht : t ∈ Ioc 0 (s/2)) :
    |2*baseLog m F s-logPair F (cut m) s t| ≤ 32*t/s := by
  have hh : t ∈ Ioc 0 Real.pi := ⟨ht.1,by linarith only [ht.2,hs.1,hs.2]⟩
  have hy : |F t| ≤ 2*t := by rw [abs_of_nonneg (h.hf.range _ hh).1];exact h.bound _ hh
  have hp : 0 < Clip.limit (cut m) := by
    have hc := (cut_mem m).1
    unfold Clip.limit
    positivity
  have he := raised hs (show |t| ≤ t by rw [abs_of_pos ht.1]) ht.2 hy (F s) hp
  have hd := raised hs (show |-t| ≤ t by rw [abs_neg,abs_of_pos ht.1]) ht.2 hy (F s) hp
  rw [add_comm s t] at he
  rw [← sub_eq_add_neg] at hd
  unfold kernelN at he hd
  rw [← neg_sub t s,Real.cos_neg] at hd
  rw [abs_sub_comm,baseLog,logPair,kernelDminus,kernelDplus,kernelN,two_mul,
    add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hd he).trans_eq (by ring))

variable {M : ℝ}

theorem weight_size (m : ℕ) (hf : Ridge.Data F)
    (hp : ∀ t ∈ Ioc (0:ℝ) Real.pi, |P t| ≤ M)
    (hs : s ∈ Ioc 0 Real.pi) (ht : t ∈ Ioc 0 Real.pi) :
    |changeWeight m F P s t| ≤ s*(2*M) := by
  have h (a b : ℝ) (ha : a ∈ Ioc (0:ℝ) Real.pi) (hb : b ∈ Ioc (0:ℝ) Real.pi) :
      |P a*w m F b| ≤ M := by
    rw [abs_mul,abs_of_pos (show 0 < w m F b from Real.exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (weight_le m (hf.range _ hb).1)).trans (hp a ha)
  rw [changeWeight,abs_mul,abs_of_pos hs.1,two_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (h _ _ hs ht) (h _ _ ht hs))) hs.1.le

theorem small (h : Prism.Order m F) (hp : ∀ t ∈ Ioc (0:ℝ) Real.pi, |P t| ≤ M)
    (hs : s ∈ Ioc 0 Real.pi) (ht : t ∈ Ioc 0 (s/2)) :
    |remainder m F P s t| ≤ 64*M*t := by
  have hh : t ∈ Ioc 0 Real.pi := ⟨ht.1,by linarith only [ht.2,hs.1,hs.2]⟩
  have hw := weight_size m h.hf hp hs hh
  rw [remainder,abs_mul]
  refine (mul_le_mul hw (pair_shift h hs ht) (abs_nonneg _) ((abs_nonneg _).trans hw)).trans_eq ?_
  have hs' := hs.1
  field_simp
  ring

end
end VortexM2.Offset
