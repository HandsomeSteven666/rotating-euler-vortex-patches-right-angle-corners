import VortexM2.MeshMix

open Set MeasureTheory Filter
namespace VortexM2.Mesh
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

open scoped Classical

def localVar (i : ℕ) (x : ℝ) := (x-node i)*(node (i+1)-x)
def variance (x : ℝ) :=
  if h : ∃ i, x ∈ cell i then localVar h.choose x else 0

theorem same_value (ha : x ∈ cell i) (hb : x ∈ cell j) :
    localVar i x = localVar j x := by
  have aux {i j : ℕ} (h : i < j) (hl : x ∈ cell i) (hu : x ∈ cell j) :
      localVar i x = localVar j x := by
    have ha := le_antisymm hl.2 ((order h).trans hu.1)
    have hb := le_antisymm (hl.2.trans (order h)) hu.1
    rw [localVar,localVar,sub_eq_zero.mpr ha.symm,sub_eq_zero.mpr hb,mul_zero,zero_mul]
  rcases lt_trichotomy i j with h|rfl|h
  · exact aux h ha hb
  · rfl
  exact (aux h hb ha).symm

theorem local_var (hx : x ∈ cell i) : variance x = localVar i x := by
  have h : ∃ j, x ∈ cell j := ⟨i,hx⟩
  rw [variance,dif_pos h]
  exact same_value h.choose_spec hx

@[simp] theorem zero_var (i : ℕ) : variance (node i) = 0 := by
  rw [local_var (show node i ∈ cell i from ⟨le_rfl,order (by omega)⟩),localVar,sub_self,zero_mul]

theorem variance_le (x : ℝ) : variance x ≤ 1/900 := by
  have h : pitch ≤ 1/15 := by unfold pitch; linarith only [Real.pi_lt_d2]
  unfold variance
  split
  · rename_i hx
    rw [localVar,step]
    nlinarith only [sq_nonneg (x-node hx.choose-pitch/2),pow_le_pow_left₀ hp.le h 2]
  norm_num

theorem mix_var (ht : t ∈ Icc 0 1) (h : share a b) :
    variance (mix t a b) = mix t (variance a) (variance b) + t*(1-t)*(b-a)^2 := by
  obtain ⟨i,ha,hb⟩ := h
  rw [local_var (show mix t a b ∈ cell i from mix_mem ht ha hb),local_var ha,local_var hb]
  unfold mix localVar
  ring

end
end VortexM2.Mesh
