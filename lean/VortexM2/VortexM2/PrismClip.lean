import VortexM2.PrismProduct

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Ridge (prec Box Frame Enclosed pp)
local notation "R" => (prec:ℝ)
variable {D S : Box} {i j l h : ℕ} {c q : ℝ}

theorem raised_lower (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : (l:ℝ) ≤ z) (hu : (i:ℝ) ≤ x+y) (hv : (j:ℝ) ≤ x*y) :
    (↑(max j (l*max l (i-l))):ℝ) ≤ max x z * max y z := by
  have ha := hz.trans (le_max_right x z)
  have hb := hz.trans (le_max_right y z)
  have hd : (i:ℝ) ≤ max x z + max y z :=
    hu.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  rw [Nat.cast_max,Nat.cast_mul,Nat.cast_max,mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
  have ht := mul_le_mul ha hb (Nat.cast_nonneg _) (hx.trans (le_max_left _ _))
  refine max_le (hv.trans (mul_le_mul (le_max_left _ _) (le_max_left _ _) hy
    (hx.trans (le_max_left _ _)))) (max_le ht ?_)
  rcases le_total l i with he|he
  · rw [Nat.cast_sub he]
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) l)]
  rw [Nat.sub_eq_zero_of_le he,Nat.cast_zero,mul_zero]
  exact (mul_self_nonneg _).trans ht

theorem raised_upper (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : z ≤ (h:ℝ)) (hu : x+y ≤ (i:ℝ)) (hv : x*y ≤ (j:ℝ)) :
    max x z * max y z ≤ (↑(max j (h*max h i)):ℝ) := by
  have he : max x z * max y z ≤ max x (h:ℝ) * max y (h:ℝ) :=
    mul_le_mul (max_le_max_left _ hz) (max_le_max_left _ hz)
      (hy.trans (le_max_left _ _)) (le_max_of_le_right (Nat.cast_nonneg _))
  rw [Nat.cast_max,Nat.cast_mul,Nat.cast_max]
  refine he.trans ?_
  rcases le_total x (h:ℝ) with hx'|hx'
  · rw [max_eq_right hx']
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      (max_le ((le_add_of_nonneg_left hx).trans (hu.trans (le_max_right _ _)))
        (le_max_left _ _)) (Nat.cast_nonneg _))
  rw [max_eq_left hx']
  rcases le_total y (h:ℝ) with hy'|hy'
  · rw [max_eq_right hy',mul_comm x]
    exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right hy).trans (hu.trans (le_max_right _ _))) (Nat.cast_nonneg _))
  rw [max_eq_left hy']
  exact le_max_of_le_left hv

def joint (d t s y z : ℝ) := max (kernelDminus d t s y) z * max (kernelDplus d t s y) z

theorem product_bounds (hd : Enclosed D d t) (hs : Enclosed S s y) (ha : 0 < D.a)
    (hb : 0 < S.a) (hz : R^2*z ∈ Icc (l:ℝ) h) :
    R^4*joint d t s y z ∈ Icc (lower D S l:ℝ) (upper D S h) := by
  obtain ⟨a,b⟩ := raw_product hd hs ha hb
  have hx : 0 ≤ R^2*kernelDminus d t s y := mul_nonneg (sq_nonneg _)
    (sub_nonneg.mpr ((Real.cos_le_one _).trans (Real.one_le_cosh _)))
  have hy : 0 ≤ R^2*kernelDplus d t s y := mul_nonneg (sq_nonneg _)
    (sub_nonneg.mpr ((Real.cos_le_one _).trans (Real.one_le_cosh _)))
  have he : R^4*joint d t s y z =
      max (R^2*kernelDminus d t s y) (R^2*z) * max (R^2*kernelDplus d t s y) (R^2*z) := by
    rw [← mul_max_of_nonneg _ _ (sq_nonneg _),← mul_max_of_nonneg _ _ (sq_nonneg _),joint]
    ring
  rw [he]
  exact ⟨raised_lower hx hy hz.1 a.1 b.1,raised_upper hx hy hz.2 a.2 b.2⟩

end
end VortexM2.Prism
