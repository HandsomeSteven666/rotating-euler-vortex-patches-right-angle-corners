import VortexM2.RatChebMidpoint
import VortexM2.ChebDerivativeBounds

namespace VortexM2
open RatInterval

theorem cheb_deriv_recurrence (n : ℕ) (x : ℝ) :
    deriv (chebEval (n+2)) x =
      2*chebEval (n+1) x+2*x*deriv (chebEval (n+1)) x-deriv (chebEval n) x := by
  have h0 := (chebEval_differentiable n).differentiableAt (x:=x)
  have h1 := (chebEval_differentiable (n+1)).differentiableAt (x:=x)
  have h := (((hasDerivAt_id x).const_mul 2).mul h1.hasDerivAt).sub h0.hasDerivAt
  change HasDerivAt (chebEval (n+2)) _ x at h
  rw [h.deriv]
  simp only [id,mul_one]

structure ChebJetGrid where
  t : RatInterval
  u : RatInterval
  dt : RatInterval
  du : RatInterval
  ds : RatInterval

def chebJetGrid (b : ℕ) (z : RatInterval) (c : List ℚ) : ℕ → ChebJetGrid
  | 0 => ⟨point 1,z,point 0,point 1,point 0⟩
  | n+1 =>
    let p := chebJetGrid b z c n
    let z2 := mulGrid b (point 2) z
    ⟨p.u,subGrid b (mulGrid b z2 p.u) p.t,p.du,
      subGrid b (addGrid b (mulGrid b (point 2) p.u) (mulGrid b z2 p.du)) p.dt,
      addGrid b p.ds (mulGrid b (point (c.getD n 0*2)) p.dt)⟩

theorem chebJetGrid_sound (b n : ℕ) (c : List ℚ) {z : RatInterval} {x : ℝ}
    (hx : z.Encloses x) :
    let p := chebJetGrid b z c n
    p.t.Encloses (chebEval n x) ∧ p.u.Encloses (chebEval (n+1) x) ∧
    p.dt.Encloses (deriv (chebEval n) x) ∧ p.du.Encloses (deriv (chebEval (n+1)) x) ∧
    p.ds.Encloses ((Finset.range n).sum fun k => (c.getD k 0:ℝ)*2*deriv (chebEval k) x) := by
  have h2 : (point 2).Encloses (2:ℝ) := by simpa only [Rat.cast_ofNat] using encloses_point 2
  have hz2 := encloses_mulGrid h2 hx b
  induction n with
  | zero =>
    refine ⟨by simpa only [Rat.cast_one] using encloses_point 1,hx,?_,?_,?_⟩
    · simpa only [chebEval,deriv_const,Rat.cast_zero] using encloses_point 0
    · simpa only [chebEval,deriv_id'',Rat.cast_one] using encloses_point 1
    · simpa only [Finset.range_zero,Finset.sum_empty,Rat.cast_zero] using encloses_point 0
  | succ n ih =>
    rcases ih with ⟨ht,hu,hdt,hdu,hds⟩
    refine ⟨hu,encloses_subGrid (encloses_mulGrid hz2 hu b) ht b,hdu,?_,?_⟩
    · change (subGrid b (addGrid b (mulGrid b (point 2) (chebJetGrid b z c n).u)
          (mulGrid b (mulGrid b (point 2) z) (chebJetGrid b z c n).du))
          (chebJetGrid b z c n).dt).Encloses (deriv (chebEval (n+2)) x)
      rw [cheb_deriv_recurrence]
      exact encloses_subGrid (encloses_addGrid (encloses_mulGrid h2 hu b)
        (encloses_mulGrid hz2 hdu b) b) hdt b
    · rw [Finset.sum_range_succ]
      have hC : (point (c.getD n 0*2)).Encloses ((c.getD n 0:ℝ)*2) := by
        simpa only [Rat.cast_mul,Rat.cast_ofNat] using encloses_point (c.getD n 0*2)
      exact encloses_addGrid hds (encloses_mulGrid hC hdt b) b

def centerPolyDerivGrid (bits : ℕ) (c : List ℚ) (z : RatInterval) : RatInterval :=
  let w := subGrid bits (mulGrid bits (point 2) z) (point 1)
  (chebJetGrid bits w c c.length).ds

theorem centerPolyDerivGrid_sound (bits : ℕ) (c : List ℚ) {z : RatInterval} {x : ℝ}
    (hx : z.Encloses x) : (centerPolyDerivGrid bits c z).Encloses (deriv (centerPolynomial c) x) := by
  rw [(centerPolynomial_hasDerivAt c x).deriv]
  refine (chebJetGrid_sound bits c.length c ?_).2.2.2.2
  exact encloses_subGrid (encloses_mulGrid (by simpa only [Rat.cast_ofNat] using encloses_point 2) hx bits)
    (by simpa only [Rat.cast_one] using encloses_point 1) bits

#print axioms centerPolyDerivGrid_sound
end VortexM2
