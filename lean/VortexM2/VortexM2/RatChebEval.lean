import VortexM2.RatIntervalGrid
import VortexM2.Candidate

namespace VortexM2
open RatInterval

def chebPairGrid (bits : ℕ) (z : RatInterval) : ℕ → RatInterval × RatInterval
  | 0 => (point 1,z)
  | n+1 =>
    let p := chebPairGrid bits z n
    (p.2,subGrid bits (mulGrid bits (mulGrid bits (point 2) z) p.2) p.1)

theorem chebPairGrid_sound (bits n : ℕ) {z : RatInterval} {x : ℝ} (hx : z.Encloses x) :
    ((chebPairGrid bits z n).1).Encloses (chebEval n x) ∧
    ((chebPairGrid bits z n).2).Encloses (chebEval (n+1) x) := by
  induction n with
  | zero => exact ⟨by simpa only [Rat.cast_one] using encloses_point 1,hx⟩
  | succ n ih =>
    constructor
    · exact ih.2
    · change (subGrid bits (mulGrid bits (mulGrid bits (point 2) z)
          (chebPairGrid bits z n).2) (chebPairGrid bits z n).1).Encloses
          (2*x*chebEval (n+1) x-chebEval n x)
      exact encloses_subGrid
        (encloses_mulGrid (encloses_mulGrid
          (by simpa only [Rat.cast_ofNat] using encloses_point 2) hx bits) ih.2 bits) ih.1 bits

def centerPolynomialGrid (bits : ℕ) (c : List ℚ) (z : RatInterval) : RatInterval :=
  let v := subGrid bits (mulGrid bits (point 2) z) (point 1)
  sumGrid bits (fun k => mulGrid bits (point (c.getD k 0)) (chebPairGrid bits v k).1) c.length

theorem centerPolynomialGrid_sound (bits : ℕ) (c : List ℚ) {z : RatInterval} {x : ℝ}
    (hx : z.Encloses x) : (centerPolynomialGrid bits c z).Encloses (centerPolynomial c x) := by
  unfold centerPolynomialGrid centerPolynomial
  apply encloses_sumGrid
  intro k _
  apply encloses_mulGrid (encloses_point _)
  apply (chebPairGrid_sound bits k _).1
  exact encloses_subGrid (encloses_mulGrid (by simpa only [Rat.cast_ofNat] using encloses_point 2) hx bits)
    (by simpa only [Rat.cast_one] using encloses_point 1) bits

#print axioms centerPolynomialGrid_sound

def chebWithSum (bits : ℕ) (z : RatInterval) (c : List ℚ) :
    ℕ → RatInterval × RatInterval × RatInterval
  | 0 => (point 1,z,point 0)
  | n+1 =>
    let (t,u,s) := chebWithSum bits z c n
    (u,subGrid bits (mulGrid bits (mulGrid bits (point 2) z) u) t,
      addGrid bits s (mulGrid bits (point (c.getD n 0)) t))

theorem chebWithSum_sound (bits n : ℕ) (c : List ℚ) {z : RatInterval} {x : ℝ}
    (hx : z.Encloses x) :
    let r := chebWithSum bits z c n
    r.1.Encloses (chebEval n x) ∧ r.2.1.Encloses (chebEval (n+1) x) ∧
      r.2.2.Encloses ((Finset.range n).sum fun k => (c.getD k 0:ℝ)*chebEval k x) := by
  induction n with
  | zero =>
    exact ⟨by simpa only [Rat.cast_one] using encloses_point 1,hx,
      by simpa only [Finset.range_zero,Finset.sum_empty,Rat.cast_zero] using encloses_point 0⟩
  | succ n ih =>
    dsimp [chebWithSum] at ih ⊢
    -- Keep the recurrence unevaluated at the variable index.
    refine ⟨ih.2.1,?_,?_⟩
    · change (subGrid bits (mulGrid bits (mulGrid bits (point 2) z)
          (chebWithSum bits z c n).2.1) (chebWithSum bits z c n).1).Encloses
          (2*x*chebEval (n+1) x-chebEval n x)
      exact encloses_subGrid
        (encloses_mulGrid (encloses_mulGrid
          (by simpa only [Rat.cast_ofNat] using encloses_point 2) hx bits) ih.2.1 bits) ih.1 bits
    · rw [Finset.sum_range_succ]
      exact encloses_addGrid ih.2.2 (encloses_mulGrid (encloses_point _) ih.1 bits) bits

def centerPolyFast (bits : ℕ) (c : List ℚ) (z : RatInterval) : RatInterval :=
  (chebWithSum bits (subGrid bits (mulGrid bits (point 2) z) (point 1)) c c.length).2.2

theorem centerPolyFast_sound (bits : ℕ) (c : List ℚ) {z : RatInterval} {x : ℝ}
    (hx : z.Encloses x) : (centerPolyFast bits c z).Encloses (centerPolynomial c x) := by
  unfold centerPolyFast centerPolynomial
  refine (chebWithSum_sound bits c.length c ?_).2.2
  exact encloses_subGrid (encloses_mulGrid (by simpa only [Rat.cast_ofNat] using encloses_point 2) hx bits)
    (by simpa only [Rat.cast_one] using encloses_point 1) bits

#print axioms centerPolyFast_sound
end VortexM2
