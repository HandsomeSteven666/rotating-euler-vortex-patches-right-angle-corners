import VortexM2.TwigChange

open Set MeasureTheory Filter
namespace VortexM2.Twig
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog
open Sap (knot cut bank time curve slope time_range)

def angle (t : ℝ) := Real.pi*Real.exp (-t)
def force (m : ℕ) (F : ℝ → ℝ) (n : ℕ) (t : ℝ) :=
  modes m F (angle t) (angle t) (n+1)

def lhs (m n i : ℕ) (t : ℝ) := slope m n i t+n*curve m n i t

def Test (m : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ i < 10, ∀ t ∈ Icc (knot i) (knot (i+1)), ∀ n < 14,
    |force m F n t-lhs m n i t| ≤ tol n

theorem recover (hs : 0 < s) : angle (time s) = s := by
  rw [angle,time,neg_sub,Real.exp_sub,Real.exp_log hs,Real.exp_log Real.pi_pos,
    mul_div_cancel₀ _ Real.pi_pos.ne']

theorem chain (ht : Test m F) (hn : n < 14) (hi : i ≤ 10) :
    Sap.Chain m F n (tol n) (bank m n) (cut i) := by
  have hn' : n < 19 := by omega
  induction i with
  | zero =>
    rw [Sap.cut_zero]
    exact Sap.Chain.top (Sap.bank_start m hn')
  | succ i ih =>
    have hh : i < 10 := by omega
    refine Sap.Chain.step (P:=curve m n i) (D:=slope m n i) ?_ (ih (by omega))
    refine ⟨Sap.cut_pos _,(Sap.cut_mono (Nat.lt_succ_self i)).le,
      (Sap.cut_mono.antitone (Nat.zero_le i)).trans_eq Sap.cut_zero,
      (Sap.segment m n i).differentiable.continuous,
      (Sap.segment m n i).derivative.differentiable.continuous,
      fun t => (Sap.segment m n i).hasDerivAt t,fun _ hs => Sap.bank_time m hn' hh hs,?_⟩
    intro s hs
    have he := ht i hh (time s) (time_range hs) n hn
    rwa [force,recover ((Sap.cut_pos _).trans_le hs.1),lhs] at he

theorem Test.tested (ht : Test m F) : Tested m F := by
  intro n hn
  rw [← Sap.cut_ten]
  exact chain ht hn le_rfl

theorem size : 2*14*10 = (280:ℕ) := by decide

end
end VortexM2.Twig
