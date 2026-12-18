import VortexM2.SepalRatio

open Filter Set
namespace VortexM2.Sepal
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {D : ℝ → ℝ}

/-- A positive difference can grow only as fast as the residual, as the
coefficient of the difference in the equation is nonpositive. -/
theorem barrier (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, HasDerivAt F (D t) t)
    (hb : ∀ t ∈ Icc a b, 0 ≤ F t → D t ≤ 1/2^95) :
    F b ≤ |F a|+1/2^94*(b-a) := by
  have hc : ContinuousOn F (Icc a b) :=
    fun _ ht => (hf _ ht).continuousAt.continuousWithinAt
  have hv (t : ℝ) : HasDerivAt (fun t => |F a|+1/2^94*(t-a)) (1/2^94) t := by
    simpa only [mul_one] using
      ((((hasDerivAt_id' t).sub_const a).const_mul (1/2^94:ℝ)).const_add |F a|)
  have hi : F a ≤ |F a|+1/2^94*(a-a) := by simpa using le_abs_self (F a)
  refine image_le_of_deriv_right_lt_deriv_boundary (f':=D) (B':=fun _ => 1/2^94)
    hc (fun t ht => (hf t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hi hv ?_
    (right_mem_Icc.mpr hab)
  intro t ht he
  exact (hb t (Ico_subset_Icc_self ht) (he.symm ▸
    add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.1)))).trans_lt
      (by norm_num)

theorem prevent (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, HasDerivAt F (D t) t)
    (hp : ∀ t ∈ Icc a b, 0 ≤ P t)
    (he : ∀ t ∈ Icc a b, |D t+P t*F t| ≤ 1/2^95) :
    |F b| ≤ |F a|+1/2^94*(b-a) := by
  have hh (t : ℝ) (ht : t ∈ Icc a b) (hu : 0 ≤ F t) : D t ≤ 1/2^95 :=
    (le_add_of_nonneg_right (mul_nonneg (hp t ht) hu)).trans (abs_le.mp (he t ht)).2
  have hn (t : ℝ) (ht : t ∈ Icc a b) (hu : 0 ≤ -F t) : -D t ≤ 1/2^95 := by
    linarith only [mul_nonneg (hp t ht) hu,(abs_le.mp (he t ht)).1]
  have hl := barrier (F:=fun t => -F t) (D:=fun t => -D t) hab
    (fun t ht => (hf t ht).neg) hn
  rw [abs_neg] at hl
  exact abs_le.mpr ⟨by linarith only [hl],barrier hab hf hh⟩

theorem increase (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) :
    |value i t-realZ t| ≤ |value i (knot i)-realZ (knot i)|+1/2^94*(t-knot i) := by
  let P := fun s => ratio (Grove.angle s)*(value i s+realZ s)
  let D := fun s => deriv i s-(-(ratio (Grove.angle s)*realZ s^2))
  have hh (s) (hs : s ∈ Icc (knot i) t) : s ∈ Icc (knot i) (knot (i+1)) :=
    ⟨hs.1,hs.2.trans ht.2⟩
  refine prevent (F:=fun s => value i s-realZ s) (D:=D) (P:=P) ht.1
    (fun s hs => (Stem.derive _ i s).sub (evolve (time_domain hi (hh s hs)))) ?_ ?_
  · intro s hs
    have hd := (Mask.near (time_domain hi (hh s hs))).domain
    exact mul_nonneg (range_ratio hd).1 (add_nonneg (range hi (hh s hs)).1
      (Bridge.zmem hd).1)
  · intro s hs
    rw [show D s+P s*(value i s-realZ s) =
      deriv i s+ratio (Grove.angle s)*value i s^2 by unfold D P;ring]
    exact drift hi (hh s hs)

end
end VortexM2.Sepal
