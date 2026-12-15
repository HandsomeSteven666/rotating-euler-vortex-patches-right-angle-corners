import VortexM2.LayerAngle

open Set MeasureTheory Filter
namespace VortexM2.Layer
open Sector Band Vertical Source
noncomputable section
variable {m : ℕ} {d t y r s x z a b u v p q g c : ℝ} {G : ℝ → ℝ}

def smallTest (m : ℕ) (d : ℝ) := test m d (Cell.bot m d) (height m (Cell.bot m d))

def minimum (m : ℕ) (d y : ℝ) :=
  min (horiz (Cell.top m) (smallTest m d) y) (horiz (Cell.bot m) (smallTest m d) y)

/-- A lower contact check at the actual angle, reduced to two fixed sections. -/
def score (m : ℕ) (d : ℝ) :=
  (∫ y, minimum m d y ∂heightMeasure (8/5))/(4*Real.pi*d^2)

theorem at_bottom (hm : 1 ≤ m) (hu : m ≤ 8) (hg : G ∈ Cell.band m)
    (hd : d ∈ Ioc 0 Real.pi) (hy : 0 < y) (hne : Cell.bot m d ≠ y) :
    minimum m d y ≤ horiz G (smallTest m d) y := by
  have ht := (bot_range m hd).1
  have hb := Cell.beta_range hm ht.le ht
  rw [Cell.beta_same m ht] at hb
  exact layer_min hg hb hy hne (bottom_angle hm hu hd hy)

theorem integrable (m : ℕ) (hd : d ∈ Ioc 0 Real.pi) :
    Integrable (minimum m d) (heightMeasure (8/5)) := by
  have i : Integrable (smallTest m d) (rect (8/5)) :=
    test_int _ _ _ _ ⟨hd.1.le,hd.2⟩
  exact (horizontal (Cell.walls m).Umono i).1.inf (horizontal (Cell.walls m).Lmono i).1

theorem bottom (hm : 1 ≤ m) (hu : m ≤ 8) (hg : G ∈ Cell.band m)
    (hd : d ∈ Ioc 0 Real.pi) :
    d^2*score m d ≤ H m G d (Cell.bot m d) := by
  have i : Integrable (smallTest m d) (rect (8/5)) :=
    test_int _ _ _ _ ⟨hd.1.le,hd.2⟩
  obtain ⟨j,h⟩ := horizontal hg.2 i
  have he := integral_mono_ae (integrable m hd) j (by
    have hn : ∀ᵐ y ∂heightMeasure (8/5), y ≠ Cell.bot m d :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [hn,ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc 0 (8/5)) measurableSet_Ioc] with y hy hy'
    exact at_bottom hm hu hg hd hy'.1 hy.symm)
  rw [← h] at he
  rw [H,real_test m hg.2.measurable ((Cell.walls m).cap hg) ⟨hd.1.le,hd.2⟩,score]
  have hp := hd.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1/(4*Real.pi)))
  exact le_of_eq (by field_simp; ring)

theorem signs (hm : 1 ≤ m) (hu : m ≤ 8) (hd : d ∈ Ioc 0 Real.pi)
    (hl : 0 < score m d) (hh : 0 < Cell.score m true d) : Cell.Signs m d := by
  intro G hg
  refine ⟨(mul_pos (sq_pos_of_pos hd.1) hl).trans_le (bottom hm hu hg hd),?_⟩
  have hp : 0 < 4*Real.pi*d^2 := by have := hd.1; positivity
  have h := Source.compare (test_int m (8/5) (Cell.top m d) (height m (Cell.top m d))
    ⟨hd.1.le,hd.2⟩) hg.1.1 hg.1.2
  simp only [Cell.score,if_true,lt_div_iff₀ hp,zero_mul] at hh
  rw [H,real_test m hg.2.measurable ((Cell.walls m).cap hg) ⟨hd.1.le,hd.2⟩]
  exact mul_neg_of_pos_of_neg (by positivity) (h.2.trans_lt (by linarith only [hh]))

end
end VortexM2.Layer
