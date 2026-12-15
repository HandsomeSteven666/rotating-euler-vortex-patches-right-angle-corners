import VortexM2.MomentsTest

open Set MeasureTheory Filter
namespace VortexM2.Moments
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
open FarQuad (rule error circle)
variable {A H : Poly} {G : ℝ → ℝ} {M c h ξ ε : ℝ} {X Z T : ℂ} {n i j : ℕ}

theorem merge (ht : Test F) (x v : ℕ → ℝ) (n : ℕ)
    (hl : Tail.cut ≤ x 0) (hh : x n ≤ Real.pi) (hx : Monotone x)
    (he : ∀ i < n, |(∫ s in x i..x (i+1), F s) - v i| ≤ c) :
    |(∫ s in (x 0)..x n, F s) - ∑ i ∈ Finset.range n, v i| ≤ (n:ℝ)*c := by
  have hi (i : ℕ) (h : i < n) := ht.sub (hl.trans (hx (Nat.zero_le i)))
    (hx (Nat.le_succ i)) ((hx (show i+1 ≤ n from h)).trans hh)
  rw [← intervalIntegral.sum_integral_adjacent_intervals (f:=F) (a:=x) (n:=n) hi,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hm := Finset.sum_le_sum (s:=Finset.range n) fun i h => he i (Finset.mem_range.mp h)
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hm

def group (F : ℝ → ℝ) (a h : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, value F (a+i*h) h

structure Block (a h b : ℝ) (n : ℕ) : Prop where
  start : Tail.cut ≤ a
  stop : b ≤ Real.pi
  step : 0 < h
  short : h ≤ 1/32
  width : 10*h ≤ a
  narrow : b ≤ 1/8 ∨ 80*h ≤ a
  eq : a+n*h = b

theorem group_bound (ht : Test F) (p : Block a h b n) :
    |(∫ s in a..b, F s) - group F a h n| ≤ (n:ℝ)*unit := by
  let x := fun i : ℕ => a+i*h
  have hx : Monotone x := by
    intro i j hij
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) p.step.le)
  have ha : x 0 = a := by simp [x]
  have hb : x n = b := p.eq
  have he (i : ℕ) (hi : i < n) : |(∫ s in x i..x (i+1), F s) - value F (x i) h| ≤ unit := by
    have hf : x (i+1) = x i + h := by simp [x,add_mul,add_assoc]
    have hu : x i+h ≤ b := by rw [← hf,← hb];exact hx hi
    have hl : a ≤ x i := ha.symm.trans_le (hx (Nat.zero_le _))
    rw [hf]
    exact ht.price _ _ ⟨pc.trans_le (p.start.trans hl),hu.trans p.stop,p.step,
      p.short,p.width.trans hl,p.narrow.imp (hu.trans ·) (·.trans hl)⟩
  have hg := merge ht x (fun i => value F (x i) h) n (ha.symm ▸ p.start)
    (hb.symm ▸ p.stop) hx he
  rw [ha,hb] at hg
  exact hg

end
end VortexM2.Moments
