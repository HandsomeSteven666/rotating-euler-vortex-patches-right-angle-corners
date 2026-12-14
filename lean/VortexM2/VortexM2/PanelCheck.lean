import VortexM2.PanelExp

namespace VortexM2.Panels
structure Node where
  x : ℚ
  c : ℚ

def angle (a : ℚ) (p : Node) := p.c/2 + a * (lo p.x/(1+lo p.x))
def vertex (r a : ℚ) (p : Node) : Bool :=
  let b := angle a p
  let z := lo (r-p.x)
  decide (0 ≤ p.x ∧ p.x < r ∧ r < N ∧ 0 ≤ b ∧ b < N ∧
    0 ≤ lo p.x ∧ 1 < z ∧ (1+hi p.x)*z ≤ lo b*(z-1))

def arg (m : ℕ) (x : ℚ) := 2/m*x
def checkW (m : ℕ) (x : ℚ) := decide (0 ≤ arg m x ∧ arg m x < N ∧ 0 < lo (arg m x))
def scale (m : ℕ) (x c : ℚ) := max (c / lo (arg m x)) (c / hi (arg m x))
def checkA (m : ℕ) (r a : ℚ) :=
  checkW m r && decide (0 ≤ a ∧ a ≤ (1 - 1/lo (arg m r))/(2/m))

def rise (p q : Node) := (q.c-p.c)/(q.x-p.x)
def price (m : ℕ) (p q : Node) :=
  let b : ℚ := 2/m
  scale m p.x (p.c/b + rise p q/b^2) +
    scale m q.x (-(q.c/b + rise p q/b^2))

def up (x : ℚ) := (⌈x * 10^7⌉ : ℚ)/10^7
def bill (m : ℕ) : Node → List Node → ℚ
  | _, [] => 0
  | p, q::qs => up (price m p q) + bill m q qs

def checkNodes (m : ℕ) (r a : ℚ) : Node → List Node → Bool
  | p, [] => vertex r a p && checkW m p.x && decide (p.x = r-1/10000)
  | p, q::qs => vertex r a p && checkW m p.x && decide (p.x < q.x) && checkNodes m r a q qs

def check (m : ℕ) (r a : ℚ) (p : Node) (ps : List Node) :=
  checkA m r a && checkNodes m r a p ps && decide (p.x = 0 ∧ bill m p ps < -(1/200))

end VortexM2.Panels
