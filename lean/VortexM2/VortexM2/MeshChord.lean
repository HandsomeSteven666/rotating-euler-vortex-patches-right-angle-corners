import VortexM2.MeshCharge

open Set MeasureTheory Filter
namespace VortexM2.Mesh
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

theorem chord (ht : t ∈ Icc 0 1) (hg : u-l = 2/75) (hy : mix t l u = y)
    (hM : 0 ≤ M) (h : ∀ x ∈ Icc l u, |G x - G y - c*(x-y)| ≤ M*(x-y)^2) :
    |G y - mix t (G l) (G u)| ≤ M * (1/5625) := by
  have hl : l ≤ u := by linarith
  have hk (x : ℝ) (hx : x ∈ Icc l u) :=
    abs_le.mp (h x hx)
  have hi := hk l (left_mem_Icc.mpr hl)
  have hj := hk u (right_mem_Icc.mpr hl)
  have he : mix t (M*(l-y)^2) (M*(u-y)^2) ≤ M * (1/5625) := by
    rw [show mix t (M*(l-y)^2) (M*(u-y)^2) = M*(t*(1-t)*(u-l)^2) by
      simp only [← hy,mix];ring,hg]
    apply mul_le_mul_of_nonneg_left _ hM
    nlinarith only [sq_nonneg (t-1/2)]
  have hr : mix t (G l - G y - c*(l-y)) (G u - G y - c*(u-y)) = mix t (G l) (G u) - G y := by
    simp only [← hy,mix];ring
  have ha := mix_mono ht hi.2 hj.2
  have hb := mix_mono ht hi.1 hj.1
  rw [hr] at ha hb
  rw [show mix t (-(M*(l-y)^2)) (-(M*(u-y)^2)) = -mix t (M*(l-y)^2) (M*(u-y)^2) by
    unfold mix; ring] at hb
  exact abs_le.mpr ⟨by linarith only [ha,he],by linarith only [hb,he]⟩

theorem short (hg : u-l = 2/75) (hy : y ∈ Icc l u) (hx : x ∈ Icc l u) :
    |x-y| ≤ 2/75 := by
  rw [← hg]
  exact abs_le.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩

theorem exp_chord (ht : t ∈ Icc 0 1) (hg : u-l = 2/75) (hy : mix t l u = y)
    (h : ∀ x ∈ Icc l u, G x = G y * Real.exp (c*(x-y))) (hp : 0 ≤ G y)
    (hc : |c| ≤ M) (hm : M ≤ 25) :
    |G y - mix t (G l) (G u)| ≤ M^2 * G y * (1/5625) := by
  have hl : l ≤ u := by linarith
  have he : y ∈ Icc l u := hy ▸ mix_mem ht (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl)
  apply chord (c := G y * c) ht hg hy (by positivity)
  intro x hx
  have hq : |c*(x-y)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (hc.trans hm) (short hg he hx) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [h x hx,show G y * Real.exp (c*(x-y)) - G y - G y * c * (x-y) =
      G y * (Real.exp (c*(x-y))-1-c*(x-y)) by ring,abs_mul,abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le hq) hp).trans ?_
  rw [mul_pow,← mul_assoc,mul_comm (G y)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr (hc.trans (le_abs_self _))) hp) (sq_nonneg _)

theorem weight_ratio (x y : ℝ) :
    weight 4 x = weight 4 y * Real.exp ((-1/2)*(x-y)) := by
  rw [weight,weight,← Real.exp_add]
  congr 1;push_cast;ring

end
end VortexM2.Mesh
