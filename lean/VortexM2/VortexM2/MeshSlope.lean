import VortexM2.MeshWaves

open Set MeasureTheory Filter
namespace VortexM2.Mesh
open Band Sector Source
noncomputable section
variable {m n N : ℕ} {M κ d t y s r a b v x z u p q k w c l : ℝ} {G L U : ℝ → ℝ}
open Fourth
open Five (corr decay freq)
variable {i j k₀ : ℕ} {a₀ a₁ b₀ b₁ r₀ r₁ : ℝ}

def segment (l u : ℝ) :=
  0 ≤ l ∧ l ≤ u ∧ u ≤ roof ∧ (u ≤ low ∨ low ≤ l) ∧ (u ≤ high ∨ high ≤ l)

def slope (x : ℝ) := x - min low x - min high x

theorem affine (hs : segment l u) : ∃ z c : ℝ, |z| ≤ 1 ∧
    ∀ x ∈ Icc l u, slope x = z*x+c ∧ |slope x| ≤ 1 := by
  obtain ⟨h₀,_,h₁,ha,hb⟩ := hs
  rcases ha with ha|ha
  · refine ⟨-1,0,by norm_num,?_⟩
    intro x hx
    have hl := h₀.trans hx.1
    have hu := hx.2.trans ha
    have hv : x ≤ high := hu.trans (by norm_num [low,high])
    rw [slope,min_eq_right hu,min_eq_right hv,abs_le]
    unfold low at hu
    constructor
    · ring
    constructor <;> linarith
  rcases hb with hb|hb
  · refine ⟨0,-low,by norm_num,?_⟩
    intro x hx
    rw [slope,min_eq_left (ha.trans hx.1),min_eq_right (hx.2.trans hb),abs_le]
    unfold low
    constructor
    · ring
    constructor <;> linarith
  refine ⟨1,-low-high,by norm_num,?_⟩
  intro x hx
  have hl := hb.trans hx.1
  have hu := hx.2.trans h₁
  rw [slope,min_eq_left (ha.trans hx.1),min_eq_left hl,abs_le]
  unfold high at hl
  unfold roof at hu
  unfold low high
  constructor
  · ring
  constructor <;> linarith only [hl,hu]

theorem product_error (hk : |k| ≤ 1) (hp : |p| ≤ 1)
    (he : p-q = k*x) (hx : |x| ≤ 2/75) :
    |Real.exp ((-1/2)*x)*p - q - (k-q/2)*x| ≤ x^2 := by
  have habs : |(-1/2:ℝ)| = 1/2 := by rw [abs_of_neg (by norm_num : (-1/2:ℝ)<0)];ring
  have hl : |(-1/2)*x| ≤ 1 := by
    rw [abs_mul,habs]
    linarith only [hx]
  have h₀ := mul_le_mul (Real.abs_exp_sub_one_sub_id_le hl) hp (abs_nonneg _) (sq_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_right hk (sq_nonneg x)
  rw [← abs_mul,mul_one] at h₀
  rw [show Real.exp ((-1/2)*x)*p - q - (k-q/2)*x =
    (Real.exp ((-1/2)*x)-1-(-1/2)*x)*p + (-1/2)*k*x^2 by
      linear_combination (1-x/2)*he]
  apply (abs_add_le _ _).trans
  rw [abs_mul ((-1/2)*k),abs_mul (-1/2),abs_of_nonneg (sq_nonneg x)]
  rw [habs]
  linarith only [h₀,h₁,sq_nonneg x]

theorem slope_chord (ht : t ∈ Icc 0 1) (hg : u-l = 2/75) (hy : mix t l u = y)
    (hs : segment l u) :
    |weight 4 y * slope y - mix t (weight 4 l * slope l) (weight 4 u * slope u)| ≤ 1/5625 := by
  have he : y ∈ Icc l u :=
    hy ▸ mix_mem ht (left_mem_Icc.mpr hs.2.1) (right_mem_Icc.mpr hs.2.1)
  obtain ⟨z,c,hz,hc⟩ := affine hs
  refine (chord (G := fun x => weight 4 x * slope x) (c := weight 4 y * (z - slope y/2))
    ht hg hy zero_le_one ?_).trans_eq (one_mul _)
  intro x hx
  have h₁ := hc x hx
  have h₂ := hc y he
  have ha : slope x - slope y = z*(x-y) := by rw [h₁.1,h₂.1];ring
  have hb := product_error hz h₁.2 ha (short hg he hx)
  dsimp only
  rw [weight_ratio x y,mul_assoc,← mul_sub,mul_assoc,← mul_sub,abs_mul,
    abs_of_pos (Vertical.wpos _ _)]
  exact mul_le_mul (weight_le 4 (hs.1.trans he.1)) hb (abs_nonneg _) zero_le_one

end
end VortexM2.Mesh
