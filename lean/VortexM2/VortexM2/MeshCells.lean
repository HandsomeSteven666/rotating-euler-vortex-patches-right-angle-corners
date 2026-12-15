import VortexM2.RimComplete
import VortexM2.FiveCurves

open Set MeasureTheory Filter
namespace VortexM2.Mesh
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

abbrev pitch := Real.pi/48
def node (i : ℕ) := (i:ℝ)*pitch
def cell (i : ℕ) := Icc (node i) (node (i+1))
def share (x y : ℝ) := ∃ i, x ∈ cell i ∧ y ∈ cell i
def mix (t a b : ℝ) := (1-t)*a+t*b

theorem hp : 0 < pitch := by unfold pitch;positivity
theorem step (i : ℕ) : node (i+1) = node i + pitch := by unfold node;push_cast;ring
theorem order : Monotone node := by
  intro i j h
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h : (i:ℝ) ≤ j) hp.le
@[simp] theorem nzero : node 0 = 0 := by simp [node]
@[simp] theorem endpt : node 48 = Real.pi := by norm_num [node,pitch];ring
theorem near : Real.pi-1/10 ≤ node 47 := by
  unfold node pitch
  push_cast
  linarith only [Real.pi_lt_d2]

theorem locate (h : i < j) (hx : x ∈ Icc (node i) (node j)) :
    ∃ n : ℕ, i ≤ n ∧ n < j ∧ x ∈ cell n := by
  induction j,h using Nat.le_induction with
  | base => exact ⟨i,le_rfl,by omega,hx⟩
  | succ k hk ih =>
    rcases le_total x (node k) with hl|hl
    · obtain ⟨m,hm,hm',hh⟩ := ih ⟨hx.1,hl⟩
      exact ⟨m,hm,by omega,hh⟩
    exact ⟨k,by omega,by omega,hl,hx.2⟩

theorem same (i : ℕ) : share (node i) (node i) :=
  ⟨i,⟨le_rfl,order (by omega)⟩,⟨le_rfl,order (by omega)⟩⟩

theorem adjacent (i : ℕ) : share (node i) (node (i+1)) :=
  ⟨i,⟨le_rfl,order (by omega)⟩,⟨order (by omega),le_rfl⟩⟩

theorem sided (h : share a b) (i : ℕ) :
    (a ≤ node i ∧ b ≤ node i) ∨ (node i ≤ a ∧ node i ≤ b) := by
  obtain ⟨j,ha,hb⟩ := h
  rcases lt_or_ge j i with he|he
  · exact Or.inl ⟨ha.2.trans (order he),hb.2.trans (order he)⟩
  exact Or.inr ⟨(order he).trans ha.1,(order he).trans hb.1⟩

theorem blend (hx : x ∈ cell i) : ∃ t ∈ Icc 0 1, mix t (node i) (node (i+1)) = x := by
  have hu := hx.2
  rw [step] at hu
  refine ⟨(x-node i)/pitch,⟨div_nonneg (sub_nonneg.mpr hx.1) hp.le,
    (div_le_one hp).mpr (by linarith)⟩,?_⟩
  rw [mix,step]
  field_simp [hp.ne']
  ring

end
end VortexM2.Mesh
