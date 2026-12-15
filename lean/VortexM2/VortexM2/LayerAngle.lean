import VortexM2.LayerCompare
import VortexM2.LayerMin

open Set MeasureTheory Filter
namespace VortexM2.Layer
open Sector Band Vertical Source
noncomputable section
variable {m : ℕ} {d t y r s x z a b u v p q g c : ℝ} {G : ℝ → ℝ}

theorem angle (hd : d ∈ Icc 0 Real.pi) : Real.cosh d*Real.cos d ≤ 1 := by
  have h (z : ℝ) (hz : z ∈ Icc 0 d) :
      Real.sinh z*Real.cos z-Real.cosh z*Real.sin z ≤ 0 := by
    have he := Edge.growth
      (f := fun x => Real.sinh x*Real.cos x-Real.cosh x*Real.sin x)
      (g := fun _ => (0:ℝ)) hz.1 (by
        intro x hx
        refine ⟨_,_,((Real.hasDerivAt_sinh x).mul (Real.hasDerivAt_cos x)).sub
          ((Real.hasDerivAt_cosh x).mul (Real.hasDerivAt_sin x)),hasDerivAt_const x (0:ℝ),?_⟩
        linarith only [mul_nonneg (Real.sinh_nonneg_iff.mpr hx.1)
          (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans (hz.2.trans hd.2)))])
    simpa using he
  have he := Edge.growth (f := fun x => Real.cosh x*Real.cos x)
    (g := fun _ => (0:ℝ)) hd.1 (by
      intro x hx
      refine ⟨_,_,(Real.hasDerivAt_cosh x).mul (Real.hasDerivAt_cos x),
        hasDerivAt_const x (0:ℝ),?_⟩
      linarith only [h x hx])
  simpa [sub_nonpos] using he

theorem direction (hd : d ∈ Ioc 0 Real.pi) (ht : t ∈ Icc 0 d)
    (he : Real.exp (-t)*Real.cos d ≤ 1-b) (hy : 0 < y) :
    b*Real.sinh y ≤ delta d t y := by
  have h : Real.cosh t*Real.cos d ≤ 1 := by
    have h' := Real.cos_le_cos_of_nonneg_of_le_pi ht.1 hd.2 ht.2
    exact (mul_le_mul_of_nonneg_left h' (Real.cosh_pos _).le).trans
      (angle ⟨ht.1,ht.2.trans hd.2⟩)
  have hcos (x : ℝ) : Real.cosh x - Real.sinh x = Real.exp (-x) := by
    rw [Real.cosh_eq,Real.sinh_eq]
    ring
  have hy' : 0 ≤ Real.cosh y - Real.sinh y := by rw [hcos]; exact (Real.exp_pos _).le
  rw [← hcos t] at he
  rw [delta,Real.cosh_sub]
  linarith only [mul_le_mul_of_nonneg_right h hy',
    mul_le_mul_of_nonneg_right he (Real.sinh_nonneg_iff.mpr hy.le)]

theorem bot_range (m : ℕ) (hd : d ∈ Ioc 0 Real.pi) :
    Cell.bot m d ∈ Ioc 0 (8/5) := by
  have w := Cell.walls m
  exact interior_height w ⟨⟨le_rfl,w.order⟩,w.Lmono⟩ hd

theorem bottom_angle (hm : 1 ≤ m) (hu : m ≤ 8) (hd : d ∈ Ioc 0 Real.pi)
    (hy : 0 < y) :
    height m (Cell.bot m d)*Real.sinh y ≤ delta d (Cell.bot m d) y := by
  have ht := bot_range m hd
  have h := (three_caps m hd).1
  unfold cap at h
  exact direction hd ⟨ht.1.le,by linarith only [h,sq_nonneg d]⟩ (exp_side hm hu hd ht) hy

end
end VortexM2.Layer
