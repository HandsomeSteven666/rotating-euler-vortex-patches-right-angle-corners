import VortexM2.ContactArcComplete

open Set MeasureTheory Filter
namespace VortexM2.Layer
open Sector Band Vertical Source
noncomputable section
variable {m : ℕ} {d t y r s x z a b u v p q g c : ℝ} {G : ℝ → ℝ}

/- The kernel divided by its positive weight is a logarithm of a
quadratic in the inverse distance u. D is half its derivative numerator. -/
def Q (p q u : ℝ) := 1-2*p*u+q*u^2
def D (p q g u : ℝ) := p-q*u-g*Q p q u
def value (c p q g u : ℝ) := 2*c-2*g*u-Real.log (Q p q u)

theorem diff_value (c g : ℝ) (hu : 0 < Q p q u) :
    HasDerivAt (value c p q g) (2*D p q g u/Q p q u) u := by
  have h : HasDerivAt (Q p q) (-2*p+2*q*u) u := by
    convert ((((hasDerivAt_id' u).const_mul (2*p)).const_sub 1).add
      ((hasDerivAt_pow 2 u).const_mul q)) using 1
    norm_num
    ring
  convert ((((hasDerivAt_id' u).const_mul (2*g)).const_sub (2*c)).sub (h.log hu.ne')) using 1
  unfold D
  field_simp
  ring

theorem orientation (hg : 0 ≤ g) (hp : g ≤ p) (hq : p^2 ≤ q)
    (hz : 0 ≤ z) (h : z ≤ v) :
    z*D p q g v ≤ v*D p q g z := by
  have hq' := (sq_nonneg p).trans hq
  have hv := hz.trans h
  unfold D Q
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hp),
    mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ g*q*z*v by positivity)]

theorem left_value (hc : 0 ≤ c) (hg : 0 ≤ g) (hp : g ≤ p) (hq : p^2 ≤ q)
    (hv : 0 < v) (hQ : 0 < Q p q v) (hd : 0 ≤ D p q g v) :
    0 ≤ value c p q g v := by
  have hq' := (sq_nonneg p).trans hq
  have he := Edge.growth (f := fun _ => (0:ℝ)) (g := value c p q g) hv.le (by
    intro z hz
    have hd' : 0 ≤ D p q g z := nonneg_of_mul_nonneg_right
      ((mul_nonneg hz.1 hd).trans (orientation hg hp hq hz.1 hz.2)) hv
    have h1 : q*v ≤ p := by
      unfold D at hd
      linarith only [hd,mul_nonneg hg hQ.le]
    have h2 : Q p q v ≤ Q p q z := by
      unfold Q
      linarith only [mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr h1),
        mul_nonneg hq' (sq_nonneg (v-z))]
    have h' := hQ.trans_le h2
    exact ⟨_,_,hasDerivAt_const z (0:ℝ),diff_value c g h',
      div_nonneg (mul_nonneg two_pos.le hd') h'.le⟩)
  have h0 : value c p q g 0 = 2*c := by simp [value,Q]
  linarith only [he,h0,hc]

theorem pos_of_drop (hq : p^2 ≤ q) (hd : D p q g z < 0) : 0 < Q p q z := by
  have hl : 0 ≤ Q p q z := by
    unfold Q
    linarith only [sq_nonneg (1-p*z),mul_le_mul_of_nonneg_right hq (sq_nonneg z)]
  apply lt_of_le_of_ne hl
  intro he
  have h1 : (p-q*z)^2 ≤ 0 := by
    have h2 : q*0 = q*Q p q z := congrArg (fun x => q*x) he
    unfold Q at h2
    linarith only [h2,hq]
  rw [D,← he,mul_zero,sub_zero] at hd
  exact (sq_pos_of_ne_zero hd.ne).not_le h1

theorem propagate (hc : 0 ≤ c) (hg : 0 ≤ g) (hp : g ≤ p) (hq : p^2 ≤ q)
    (hv : 0 < v) (hQ : 0 < Q p q v) (h : v ≤ u)
    (hu : 0 ≤ value c p q g u) : 0 ≤ value c p q g v := by
  rcases le_or_gt 0 (D p q g v) with hd|hd
  · exact left_value hc hg hp hq hv hQ hd
  have he := Edge.growth (f := value c p q g) (g := fun _ => (0:ℝ)) h (by
    intro z hz
    have hd' : D p q g z < 0 := neg_of_mul_neg_right
      ((orientation hg hp hq hv.le hz.1).trans_lt (mul_neg_of_pos_of_neg (hv.trans_le hz.1) hd))
      hv.le
    have h' := pos_of_drop hq hd'
    exact ⟨_,_,diff_value c g h',hasDerivAt_const z (0:ℝ),
      (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hd') h').le⟩)
  linarith only [he,hu]

end
end VortexM2.Layer
