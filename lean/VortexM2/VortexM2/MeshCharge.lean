import VortexM2.MeshMoments

open Set MeasureTheory Filter
namespace VortexM2.Mesh
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

def fourSum (F H : ℝ → ℝ → ℝ) (y : ℝ) := F low y + F high y + H roof y + H 0 y

theorem fourSum_le {F H : ℝ → ℝ → ℝ} (hf : ∀ d, Continuous (F d)) (hh : ∀ d, Continuous (H d))
    (hu : ∀ d l u, Five.Side l u d → (∫ y in l..u, F d y) ≤ p)
    (hv : ∀ d l u, Five.Side l u d → (∫ y in l..u, H d y) ≤ q) :
    Integrable (fourSum F H) (heightMeasure roof) ∧
      (∫ y, fourSum F H y ∂heightMeasure roof) ≤ 2*p+2*p+q+q := by
  have i := cont_int (hf low)
  have j := cont_int (hf high)
  have k := cont_int (hh roof)
  have z := cont_int (hh 0)
  refine ⟨((i.add j).add k).add z,?_⟩
  unfold fourSum
  have ij : Integrable (fun y => F low y + F high y) (heightMeasure roof) := i.add j
  have ijk : Integrable (fun y => F low y + F high y + H roof y) (heightMeasure roof) := ij.add k
  rw [integral_add ijk z,integral_add ij k,integral_add i j]
  exact add_le_add (add_le_add (add_le_add
    (split_le (by norm_num [low,roof,mem_Icc]) (hf low) (hu low))
    (split_le (by norm_num [high,roof,mem_Icc]) (hf high) (hu high)))
    (outer_le (Or.inr rfl) _ (hv roof))) (outer_le (Or.inl rfl) _ (hv 0))

def angularCost := fourSum (price (2/900)) (price (1/900))

theorem angularCost_le : Integrable angularCost (heightMeasure roof) ∧
    (∫ y, angularCost y ∂heightMeasure roof) ≤ 53/1000 := by
  obtain ⟨hi,hu⟩ := fourSum_le (price_cont (2/900)) (price_cont (1/900))
    (fun _ _ _ h => price_le h (by norm_num)) (fun _ _ _ h => price_le h (by norm_num))
  exact ⟨hi,hu.trans (by norm_num)⟩

theorem pay (hc : variance d + variance r ≤ c) (y t : ℝ) :
    weight 4 y * (|corr d r (t-y) - modes d r (t-y)| + pen d r (t-y)) ≤ price c t y := by
  rw [pen,price,amp_one,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (tax_le _ _ _) (Vertical.wpos _ _).le)
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (env_pos _))
      (Vertical.wpos _ _).le).trans_eq (by ring))

theorem charge (a b y r : ℝ) : weight 4 y * Fourth.balance a b y r ≤
    adjusted a b y r + angularCost y := by
  have h (d : ℝ) : variance d + variance r ≤ 2/900 := by
    linarith only [variance_le d,variance_le r]
  have he : variance Real.pi = 0 := by simpa using zero_var 48
  have hz : variance 0 = 0 := by simpa using zero_var 0
  have h₁ := pay (h a) y low
  have h₂ := pay (h b) y high
  have h₃ := pay (show variance Real.pi + variance r ≤ 1/900 by rw [he,zero_add];exact variance_le r) y roof
  have h₄ := pay (show variance 0 + variance r ≤ 1/900 by rw [hz,zero_add];exact variance_le r) y 0
  unfold angularCost fourSum adjusted cost Fourth.balance score
  have hu := (Vertical.wpos 4 y).le
  apply le_trans _ (add_le_add le_rfl (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄))
  rw [← mul_add,← mul_add,← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ hu
  linear_combination le_abs_self (corr a r (low-y) - modes a r (low-y)) +
    le_abs_self (corr b r (high-y) - modes b r (high-y)) +
    neg_le_abs (corr Real.pi r (roof-y) - modes Real.pi r (roof-y)) +
    neg_le_abs (corr 0 r (0-y) - modes 0 r (0-y))

theorem interior (h : AngularGrid (-53/1000)) : Rim.Interior := by
  intro a ha b hb
  obtain ⟨f,hi,hf,hg⟩ := angular h ha hb
  obtain ⟨hj,he⟩ := angularCost_le
  refine ⟨fun y => f y + angularCost y,hi.add hj,?_,?_⟩
  · rw [integral_add hi hj]
    linarith only [hf,he]
  filter_upwards [hg] with y hy
  exact fun r hr => (charge a b y r).trans (add_le_add_right (hy r hr) _)

end
end VortexM2.Mesh
