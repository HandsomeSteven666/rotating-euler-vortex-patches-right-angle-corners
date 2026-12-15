import VortexM2.MeshTax

open Set MeasureTheory Filter
namespace VortexM2.Mesh
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

def amplitude (f : ℕ → ℝ) (d y : ℝ) :=
  sum24 (fun n => f n * (weight 4 y * decay (d-y)^n))

theorem amp_cont (f : ℕ → ℝ) (d : ℝ) : Continuous (amplitude f d) := by
  unfold amplitude sum24 weight decay
  fun_prop

theorem amp_le (h : Five.Side l u d) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    (∫ y in l..u, amplitude f d y) ≤ sum24 (fun n => f n * (1/(n:ℝ))) := by
  unfold amplitude sum24
  rw [intervalIntegral.integral_finset_sum]
  · exact Finset.sum_le_sum (fun i _ => by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (moment_mem h (Nat.succ_pos i)).2 (hf _))
  intro i _
  exact (show Continuous (fun y => f (i+1) * (weight 4 y * decay (d-y)^(i+1))) by
    unfold weight decay; fun_prop).intervalIntegrable _ _

theorem amp_one (d y : ℝ) :
    amplitude (fun _ => 1) d y = weight 4 y * envelope (d-y) := by
  simp only [amplitude,sum24,envelope,one_mul,Finset.mul_sum]

theorem harmonic : sum24 (fun n => 1 * (1/(n:ℝ))) ≤ 19/5 := by
  have h : (∑ n ∈ Finset.range 24, 1 * (1/((n+1:ℕ):ℚ))) ≤ 19/5 := by decide +kernel
  unfold sum24
  have g := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at g ⊢
  exact g

def price (c d y : ℝ) := weight 4 y * tax (d-y) + c * amplitude (fun _ => 1) d y

theorem price_cont (c d : ℝ) : Continuous (price c d) :=
  ((weight_cont _).mul (tax_cont.comp (continuous_const.sub continuous_id'))).add
    (continuous_const.mul (amp_cont _ _))

theorem price_le (h : Five.Side l u d) (hc : 0 ≤ c) :
    (∫ y in l..u, price c d y) ≤ 1/576 + c*(19/5) := by
  unfold price
  have ht : Continuous (fun y => tax (d-y)) := tax_cont.comp (continuous_const.sub continuous_id')
  rw [intervalIntegral.integral_add
    (mass_int ht _ _)
    (((amp_cont _ _).intervalIntegrable _ _).const_mul _),intervalIntegral.integral_const_mul]
  exact add_le_add (tax_mass h) (mul_le_mul_of_nonneg_left
    ((amp_le h (fun _ => zero_le_one)).trans harmonic) hc)

theorem split_le (h : d ∈ Icc (0:ℝ) roof) (hi : Continuous G)
    (he : ∀ l u, Five.Side l u d → (∫ y in l..u, G y) ≤ p) :
    (∫ y, G y ∂heightMeasure roof) ≤ 2*p := by
  rw [heightMeasure,← intervalIntegral.integral_of_le (h.1.trans h.2),
    ← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable 0 d)
      (hi.intervalIntegrable d roof),two_mul]
  exact add_le_add (he _ _ ⟨le_rfl,h.1,Or.inl le_rfl⟩) (he _ _ ⟨h.1,h.2,Or.inr le_rfl⟩)

theorem outer_le (hd : d = 0 ∨ d = roof) (G : ℝ → ℝ)
    (he : ∀ l u, Five.Side l u d → (∫ y in l..u, G y) ≤ p) :
    (∫ y, G y ∂heightMeasure roof) ≤ p := by
  have hr : 0 ≤ roof := by norm_num [roof]
  rw [heightMeasure,← intervalIntegral.integral_of_le hr]
  exact he _ _ ⟨le_rfl,hr,hd.symm.imp Eq.ge Eq.le⟩

theorem cont_int (hi : Continuous G) : Integrable G (heightMeasure roof) :=
  (hi.intervalIntegrable 0 roof).1

end
end VortexM2.Mesh
