import VortexM2.SapPoly

open Set MeasureTheory Filter
namespace VortexM2.Sap
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog

def cut (i : ℕ) := Real.pi*Real.exp (-knot i)

theorem cut_pos (i : ℕ) : 0 < cut i := by unfold cut;positivity

theorem knot_mono : StrictMono knot :=
  strictMono_nat_of_lt_succ fun i => sub_pos.mp (positive i)

theorem cut_mono : StrictAnti cut := by
  intro i j hij
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg (knot_mono hij))) Real.pi_pos

theorem cut_zero : cut 0 = Real.pi := by simp [cut,knot]

theorem cut_ten : cut 10 = floorAngle := by norm_num [cut,knot,floorAngle]

theorem time_cut (i : ℕ) : time (cut i) = knot i := by
  rw [time,cut,Real.log_mul Real.pi_pos.ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

theorem time_range (hs : s ∈ Icc (cut (i+1)) (cut i)) :
    time s ∈ Icc (knot i) (knot (i+1)) := by
  have h1 := Real.log_le_log (cut_pos _) hs.1
  have h2 := Real.log_le_log ((cut_pos _).trans_le hs.1) hs.2
  have h3 := time_cut i
  have h4 := time_cut (i+1)
  unfold time at h3 h4 ⊢
  constructor <;> linarith only [h1,h2,h3,h4]

def roll (m n : ℕ) (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => if knot k ≤ t then curve m n k t else roll m n t k

def bank (m : ℕ) : Bank := fun n s => roll m n (time s) 10

theorem join_curve (m : ℕ) (hn : n < 19) (hi : i+1 < 10) :
    curve m n (i+1) (knot (i+1)) = curve m n i (knot (i+1)) := by
  rw [begin_curve,end_curve,(joint m hn).2 i hi]

theorem roll_eq (m : ℕ) (hn : n < 19) (ht : t ∈ Icc (knot i) (knot (i+1)))
    (hi : i < k) (hk : k ≤ 10) : roll m n t k = curve m n i t := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [roll]
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with he|he
    · subst k
      rw [if_pos ht.1]
    split
    next hc =>
      have hj := knot_mono.monotone (show i+1 ≤ k by omega)
      have heq := le_antisymm (hc.trans ht.2) hj
      have ha := knot_mono.injective heq
      rw [ha] at hc ⊢
      rw [le_antisymm ht.2 hc]
      exact join_curve m hn (by omega)
    next => exact ih he (by omega)

theorem bank_time (m : ℕ) (hn : n < 19) (hi : i < 10)
    (hs : s ∈ Icc (cut (i+1)) (cut i)) :
    bank m n s = curve m n i (time s) := roll_eq m hn (time_range hs) hi le_rfl

theorem bank_start (m : ℕ) (hn : n < 19) : bank m n Real.pi = 0 := by
  rw [← cut_zero,bank_time m hn (by decide : 0 < 10) ⟨(cut_mono (by decide : 0 < 1)).le,le_rfl⟩,
    time_cut,begin_curve,(joint m hn).1,Int.cast_zero,mul_zero]

/-- The only residual tests for the fixed bank involve the pointwise forcing,
not an integral or a recurrence. -/
def Test (m : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ n < 19, ∀ i < 10, ∀ s ∈ Icc (cut (i+1)) (cut i),
    |modes m F s s (n+1)-(slope m n i (time s)+n*curve m n i (time s))| ≤ tolerance n

theorem chain (ht : Test m F) (hn : n < 19) (hi : i ≤ 10) :
    Chain m F n (tolerance n) (bank m n) (cut i) := by
  induction i with
  | zero =>
    rw [cut_zero]
    exact Chain.top (bank_start m hn)
  | succ i ih =>
    have hh : i < 10 := by omega
    refine Chain.step (P:=curve m n i) (D:=slope m n i) ?_ (ih (by omega))
    refine ⟨cut_pos _,(cut_mono (Nat.lt_succ_self i)).le,?_,
      (segment m n i).differentiable.continuous,
      (segment m n i).derivative.differentiable.continuous,
      fun t => (segment m n i).hasDerivAt t,fun _ hs => bank_time m hn hh hs,ht n hn i hh⟩
    exact (cut_mono.antitone (Nat.zero_le i)).trans_eq cut_zero

theorem Test.checked (ht : Test m F) : Checked m F (bank m) := by
  intro n hn
  rw [← cut_ten]
  exact chain ht hn le_rfl

end
end VortexM2.Sap
