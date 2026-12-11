import VortexM2.CertifiedNumericInterface
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace VortexM2
open Set

theorem damped_scalar_upper {f g k : ℝ → ℝ} {a b B : ℝ}
    (hB : 0 ≤ B) (hf : Continuous f)
    (hd : ∀ y ∈ Ioo a b, HasDerivAt f (g y-k y*f y) y)
    (hk : ∀ y ∈ Ioo a b, 1 ≤ k y)
    (hg : ∀ y ∈ Ioo a b, g y ≤ B) (ha : f a ≤ B) :
    ∀ x ∈ Icc a b, f x ≤ B := by
  intro x hx
  by_contra! hbad
  let S := Icc a x ∩ {y | f y ≤ B}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le hf continuous_const)
  have hNE : S.Nonempty := ⟨a,⟨le_rfl,hx.1⟩,ha⟩
  obtain ⟨r,hr⟩ := hS.exists_isGreatest hNE
  have hra : a ≤ r := hr.1.1.1
  have hrx : r ≤ x := hr.1.1.2
  have hrB : f r ≤ B := hr.1.2
  have hdom (y : ℝ) (hy : y∈interior (Icc r x)) : y∈Ioo a b := by
    rw [interior_Icc] at hy
    exact ⟨lt_of_le_of_lt hra hy.1,lt_of_lt_of_le hy.2 hx.2⟩
  have hanti : AntitoneOn f (Icc r x) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=fun y => g y-k y*f y) (convex_Icc r x) hf.continuousOn
    · intro y hy
      exact (hd y (hdom y hy)).hasDerivWithinAt
    · intro y hy
      have hD := hdom y hy
      rw [interior_Icc] at hy
      have hY : B < f y := by
        by_contra! h
        exact (not_le_of_gt hy.1) (hr.2 (show y∈S from ⟨⟨hD.1.le,hy.2.le⟩,h⟩))
      have hm := mul_le_mul_of_nonneg_right (hk y hD) (hB.trans hY.le)
      rw [one_mul] at hm
      linarith [hg y hD]
  exact (not_le_of_gt hbad) ((hanti ⟨le_rfl,hrx⟩ ⟨hrx,le_rfl⟩ hrx).trans hrB)

theorem damped_scalar_abs_bound {f g k : ℝ → ℝ} {a b B : ℝ}
    (hB : 0 ≤ B) (hf : Continuous f)
    (hd : ∀ y ∈ Ioo a b, HasDerivAt f (g y-k y*f y) y)
    (hk : ∀ y ∈ Ioo a b, 1 ≤ k y)
    (hg : ∀ y ∈ Ioo a b, |g y| ≤ B) (ha : |f a| ≤ B) :
    ∀ x ∈ Icc a b, |f x| ≤ B := by
  have hplus := damped_scalar_upper hB hf hd hk
    (fun y hy => (le_abs_self _).trans (hg y hy)) ((le_abs_self _).trans ha)
  have hminus := damped_scalar_upper (f:=fun y => -f y) (g:=fun y => -g y) hB hf.neg ?_ hk
    (fun y hy => (neg_le_abs _).trans (hg y hy)) ((neg_le_abs _).trans ha)
  · intro x hx
    have hn : -f x ≤ B := hminus x hx
    exact abs_le.mpr ⟨by linarith,hplus x hx⟩
  · intro y hy
    convert (hd y hy).neg using 1
    ring

#print axioms damped_scalar_abs_bound
end VortexM2
