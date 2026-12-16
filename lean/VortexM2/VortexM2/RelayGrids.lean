import VortexM2.RelayRun

open Set MeasureTheory Filter
namespace VortexM2.Relay
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}

def early : Grid (1/2^200) (1/8) :=
  modeGrid (by positivity) (by norm_num) (by decide : 0 < 132) (N:=197) (by norm_num)

def late : Grid (1/8) Real.pi :=
  modeGrid (by positivity) (by linarith only [Real.pi_gt_three]) (by decide : 0 < 1056)
    (N:=5) (by linarith only [Real.pi_lt_four])

theorem early_count : early.count = 26004 := rfl
theorem late_count : late.count = 5280 := rfl

theorem valid_grid (ha : 0 < a) (hl : a ≤ b) (hn : 0 < n) (hb : b ≤ a*2^k)
    (hp : b ≤ Real.pi) (hs : n = 1056 ∨ b ≤ 1/8 ∧ n = 132) :
    Valid (modeGrid ha hl hn hb) := by
  let q := modeGrid ha hl hn hb
  refine ⟨ha,hp,fun i hi => ?_⟩
  rcases (q.step i).eq_or_lt with hw|hw
  · left
    change 1056*q.width i ≤ q.edge i
    rw [← hw,mul_zero]
    exact ha.le.trans (q.left i)
  have he := mode_rate ha hl hn hb i hi hw
  rw [sub_zero] at he
  change (n:ℝ)*q.width i ≤ q.edge i at he
  rcases hs with heq|⟨he',heq⟩
  · left
    rw [heq,Nat.cast_ofNat] at he
    exact he
  right
  rw [heq,Nat.cast_ofNat] at he
  exact ⟨(q.right hi).trans he',he⟩

theorem early_ok : Valid early :=
  by unfold early; apply valid_grid <;> [linarith only [Real.pi_gt_three]; exact Or.inr ⟨le_rfl,rfl⟩]

theorem late_ok : Valid late := by
  unfold late
  apply valid_grid <;> [exact le_rfl; exact Or.inl rfl]

end
end VortexM2.Relay
