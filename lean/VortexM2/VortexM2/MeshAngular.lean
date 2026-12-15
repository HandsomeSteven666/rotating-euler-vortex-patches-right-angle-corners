import VortexM2.MeshModes

open Set MeasureTheory Filter
namespace VortexM2.Mesh
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

theorem env_pos (v : ℝ) : 0 ≤ envelope v := by
  unfold envelope sum24
  exact Finset.sum_nonneg (fun _ _ => pow_nonneg (Real.exp_pos _).le _)

theorem error (ht : t ∈ Icc 0 1) (ha : share a₀ a₁) (hr : share r₀ r₁) (v : ℝ) :
    |modes (mix t a₀ a₁) (mix t r₀ r₁) v -
      mix t (modes a₀ r₀ v) (modes a₁ r₁ v)| ≤
      pen (mix t a₀ a₁) (mix t r₀ r₁) v - mix t (pen a₀ r₀ v) (pen a₁ r₁ v) := by
  rw [pen,pen,pen,mix_var ht ha,mix_var ht hr]
  apply le_trans (b := envelope v*(t*(1-t)*((a₁-a₀)^2+(r₁-r₀)^2))) _ (by unfold mix;exact le_of_eq (by ring))
  apply sum_cost
  intro n hn
  have he := tone_error (a₀ := a₀) (a₁ := a₁) (r₀ := r₀) (r₁ := r₁) ht hn
  have hp : 0 ≤ decay v^n := pow_nonneg (Real.exp_pos _).le n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hp)
  rw [← abs_of_nonneg hp,← abs_mul]
  exact le_of_eq (congrArg _ (by unfold mode mix; ring))

def score (a b y r : ℝ) :=
  2*(Real.pi-r)*(y-min low y-min high y) + modes a r (low-y) + modes b r (high-y) -
    modes Real.pi r (roof-y) - modes 0 r (0-y)

def cost (a b y r : ℝ) :=
  pen a r (low-y) + pen b r (high-y) + pen Real.pi r (roof-y) + pen 0 r (0-y)

def adjusted (a b y r : ℝ) := weight 4 y * (score a b y r - cost a b y r)

theorem mix_score (ht : t ∈ Icc 0 1) (ha : share a₀ a₁) (hb : share b₀ b₁)
    (hr : share r₀ r₁) (y : ℝ) :
    adjusted (mix t a₀ a₁) (mix t b₀ b₁) y (mix t r₀ r₁) ≤
      mix t (adjusted a₀ b₀ y r₀) (adjusted a₁ b₁ y r₁) := by
  have h₁ := (abs_le.mp (error ht ha hr (low-y))).2
  have h₂ := (abs_le.mp (error ht hb hr (high-y))).2
  have h₃ := (abs_le.mp (error ht (show share Real.pi Real.pi by simpa using same 48) hr (roof-y))).1
  have h₄ := (abs_le.mp (error ht (show share 0 0 by simpa using same 0) hr (0-y))).1
  rw [equal] at h₃ h₄
  have hmul (p q : ℝ) : mix t (weight 4 y*p) (weight 4 y*q) = weight 4 y*mix t p q := by
    unfold mix;ring
  unfold adjusted score cost
  rw [hmul]
  apply mul_le_mul_of_nonneg_left _ (Vertical.wpos _ _).le
  simp only [mix.eq_def t (modes _ _ _) _,mix.eq_def t (pen _ _ _) _] at h₁ h₂ h₃ h₄
  rw [mix.eq_def t (_-_) (_-_)]
  have hl : Real.pi - mix t r₀ r₁ = (1-t)*(Real.pi-r₀) + t*(Real.pi-r₁) := by unfold mix;ring
  rw [hl]
  linear_combination h₁ + h₂ + h₃ + h₄

theorem grid_adjust (i j n : ℕ) (y : ℝ) :
    adjusted (node i) (node j) y (node n) = weight 4 y * score (node i) (node j) y (node n) := by
  have hp : variance Real.pi = 0 := by simpa using zero_var 48
  have hz : variance 0 = 0 := by simpa using zero_var 0
  simp [adjusted,cost,pen,hp,hz]

end
end VortexM2.Mesh
