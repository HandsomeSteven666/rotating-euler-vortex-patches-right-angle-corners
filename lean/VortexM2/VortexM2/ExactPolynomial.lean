import VortexM2.BernsteinBounds
import VortexM2.RecenterWeights

namespace VortexM2
namespace QPoly

abbrev P := List ℚ

def add : P → P → P
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b)::add as bs

def scale (a : ℚ) (p : P) : P := p.map (a * ·)

def mul (p q : P) : P :=
  match p with
  | [] => []
  | a::ps => add (scale a q) (0::mul ps q)

def comp (p q : P) : P :=
  match p with
  | [] => []
  | a::ps => add [a] (mul q (comp ps q))

noncomputable def eval : P → ℝ → ℝ
  | [], _ => 0
  | a::as, x => (a : ℝ) + x * eval as x

theorem eval_add (p q : P) (x : ℝ) : eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons a ps ih =>
    cases q with
    | nil => simp [add, eval]
    | cons b bs =>
      simp only [add, eval, Rat.cast_add, ih]
      ring

theorem eval_scale (a : ℚ) (p : P) (x : ℝ) : eval (scale a p) x = (a : ℝ)*eval p x := by
  induction p with
  | nil => simp [scale, eval]
  | cons b ps ih =>
    simp only [scale, List.map_cons, eval, Rat.cast_mul]
    simp only [scale] at ih
    rw [ih]
    ring

theorem eval_mul (p q : P) (x : ℝ) : eval (mul p q) x = eval p x * eval q x := by
  induction p with
  | nil => simp [mul, eval]
  | cons a ps ih =>
    simp only [mul, eval_add, eval_scale, eval, Rat.cast_zero, zero_add, ih]
    ring

theorem eval_comp (p q : P) (x : ℝ) : eval (comp p q) x = eval p (eval q x) := by
  induction p with
  | nil => simp [comp, eval]
  | cons a ps ih =>
    simp [comp, eval_add, eval_mul, eval, ih]

theorem eval_eq_sum (p : P) (x : ℝ) :
    eval p x = (Finset.range p.length).sum fun j => (p.getD j 0 : ℝ) * x^j := by
  induction p with
  | nil => simp [eval]
  | cons a ps ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [eval, List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, ih]
    rw [Finset.mul_sum, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring

def cheb : ℕ → P
  | 0 => [1]
  | 1 => [-1,2]
  | n+2 => add (mul [-2,4] (cheb (n+1))) (scale (-1) (cheb n))

theorem eval_cheb (n : ℕ) (x : ℝ) : eval (cheb n) x = chebEval n (2*x-1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb, eval, chebEval]
  | one => simp [cheb, eval, chebEval]; ring
  | more n h0 h1 =>
    simp only [cheb, eval_add, eval_mul, eval_scale, h0, h1, chebEval, eval,
      Rat.cast_ofNat, Rat.cast_neg]
    ring

def weightedCheb (k : ℕ) : List ℚ → P
  | [] => []
  | a::as => add (scale a (cheb k)) (weightedCheb (k+1) as)

theorem eval_weightedCheb (k : ℕ) (c : List ℚ) (x : ℝ) :
    eval (weightedCheb k c) x =
      (Finset.range c.length).sum fun n => (c.getD n 0 : ℝ) * chebEval (k+n) (2*x-1) := by
  induction c generalizing k with
  | nil => simp [weightedCheb, eval]
  | cons a cs ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [weightedCheb, eval_add, eval_scale, eval_cheb, ih, List.getD_cons_succ,
      List.getD_cons_zero, Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show k + (j+1) = k+1+j by omega]

def difference : P := mul [0,1] (add (weightedCheb 0 oldCoefficients)
  (scale (-1) (weightedCheb 0 newCoefficients)))

theorem eval_difference (x : ℝ) : eval difference x = centerDiffPoly x := by
  simp only [difference, centerDiffPoly, centerPolynomial, eval_mul, eval_add, eval_scale,
    eval_weightedCheb, Nat.zero_add, eval, Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
  ring

def restricted (a b : ℚ) : P := comp difference [a,b-a]

theorem eval_restricted (a b : ℚ) (x : ℝ) :
    eval (restricted a b) x = centerDiffPoly ((a : ℝ) + x*((b : ℝ)-a)) := by
  simp [restricted, eval_comp, eval, eval_difference]

def nextCheb (a b : P) : P := add (mul [-2,4] b) (scale (-1) a)

def weightedFrom : List ℚ → P → P → P
  | [], _, _ => []
  | c::cs, a, b => add (scale c a) (weightedFrom cs b (nextCheb a b))

theorem weightedFrom_cheb (cs : List ℚ) (k : ℕ) :
    weightedFrom cs (cheb k) (cheb (k+1)) = weightedCheb k cs := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    have hnext : nextCheb (cheb k) (cheb (k+1)) = cheb (k+1+1) := by
      rfl
    simp [weightedFrom, weightedCheb, hnext, ih]

def differenceFast : P := mul [0,1] (add (weightedFrom oldCoefficients [1] [-1,2])
  (scale (-1) (weightedFrom newCoefficients [1] [-1,2])))

theorem differenceFast_eq : differenceFast = difference := by
  unfold differenceFast difference
  have ho := weightedFrom_cheb oldCoefficients 0
  have hn := weightedFrom_cheb newCoefficients 0
  rw [show cheb 0 = [1] from rfl, show cheb (0+1) = [-1,2] from rfl] at ho hn
  rw [ho, hn]

def linearComp (a b : ℚ) : P → P
  | [] => []
  | c::cs =>
    let q := linearComp a b cs
    match q with
    | [] => [c]
    | e::es => add [c] (add (scale a (e::es)) (0::scale b (e::es)))

theorem eval_linearComp (a b : ℚ) (p : P) (x : ℝ) :
    eval (linearComp a b p) x = eval p ((a : ℝ) + x*b) := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    have he : eval (linearComp a b (c::cs)) x =
        c + ((a : ℝ) + x*b)*eval (linearComp a b cs) x := by
      conv_lhs => unfold linearComp
      generalize hq : linearComp a b cs = q
      cases q with
      | nil => simp [eval]
      | cons e es =>
        simp only [eval_add, eval_scale, eval, Rat.cast_zero, zero_add, mul_zero, add_zero]
        ring
    rw [he, ih]
    rfl

def restrictedFast (a b : ℚ) : P := linearComp a (b-a) differenceFast

theorem eval_restrictedFast (a b : ℚ) (x : ℝ) :
    eval (restrictedFast a b) x = centerDiffPoly ((a : ℝ)+(b-a : ℚ)*x) := by
  rw [restrictedFast, eval_linearComp, differenceFast_eq, eval_difference]
  congr 2
  ring

def fastChoose (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

@[simp] theorem fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

def bernCoeff (p : P) (n j : ℕ) : ℚ :=
  ((List.range (n+1)).map fun k => p.getD k 0 * ((fastChoose j k : ℚ)/(fastChoose n k : ℚ))).sum

def leafChecks (p : P) (n : ℕ) (bound : ℚ) : Bool :=
  (p.length == n+1) && (List.range (n+1)).all (fun j =>
    decide (-bound ≤ bernCoeff p n j) && decide (bernCoeff p n j ≤ bound))

end QPoly
end VortexM2

#print axioms VortexM2.QPoly.eval_difference
#print axioms VortexM2.QPoly.eval_restricted

#print axioms VortexM2.QPoly.differenceFast_eq

#print axioms VortexM2.QPoly.eval_restrictedFast
