import VortexM2.SapPole

open Set MeasureTheory Filter
namespace VortexM2.Sap
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog

def tolerance (n : ℕ) : ℝ := 8^n/2^80

theorem tail (hn : 19 ≤ n) : (3:ℝ)*(2/5)^(n+1) ≤ tolerance n := by
  have hh := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/5) (by norm_num)
    (Nat.add_le_add_right hn 1)
  have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) hn
  unfold tolerance
  linarith only [hh,ht]

theorem high (hm : m ∈ Icc 2 3) (hn : 19 ≤ n) (F : ℝ → ℝ) :
    Chain m F n (tolerance n) (fun _ => 0) floorAngle := by
  have hu : floorAngle ≤ Real.pi := by
    unfold floorAngle
    exact mul_le_of_le_one_right Real.pi_pos.le (Real.exp_le_one_iff.mpr (by norm_num))
  refine Chain.step (P:=fun _ => 0) (D:=fun _ => 0)
    ⟨floor_pos,hu,le_rfl,continuous_const,continuous_const,fun t => hasDerivAt_const t 0,
      fun _ _ => rfl,?_⟩ (Chain.top rfl)
  intro s hs
  simp only [mul_zero,add_zero,sub_zero]
  exact (modes_bound hm ⟨floor_pos.trans_le hs.1,hs.2⟩ F (n+1)).trans (tail hn)

abbrev Bank := ℕ → ℝ → ℝ

def Checked (m : ℕ) (F : ℝ → ℝ) (Q : Bank) : Prop :=
  ∀ n < 19, Chain m F n (tolerance n) (Q n) floorAngle

def approx (Q : Bank) (m : ℕ) (h : ℝ) : ℕ → ℝ
  | 0 => zero m h
  | n+1 => if n < 19 then h*Q n h else 0

theorem estimate {Q : Bank} (hm : m ∈ Icc 2 3) (hf : Measurable F) (hc : Checked m F Q)
    (hh : h ∈ Icc floorAngle Real.pi) (n : ℕ) :
    |moment m F h (n+1) - approx Q m h (n+1)| ≤ 8^n*(h*128/2^80) := by
  have he : 0 ≤ tolerance n := by unfold tolerance;positivity
  have ht : tolerance n*h*128 = 8^n*(h*128/2^80) := by unfold tolerance;ring
  have hn : 1 ≤ m := le_trans (by decide) hm.1
  rw [approx,← ht]
  split
  next ha => exact (hc n ha).approx hn hf he hh
  next ha =>
    have hi := (high hm (le_of_not_gt ha) F).approx hn hf he hh
    rw [mul_zero] at hi
    exact hi

end
end VortexM2.Sap
