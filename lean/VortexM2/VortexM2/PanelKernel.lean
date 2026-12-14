namespace VortexM2.TracePanel

/-- Endpoints in units 1/40 of L. The number of roots is the number of caps. -/
structure Panel where
  lo : Nat
  hi : Nat
  majorant : Nat
  coeffs : List Nat

def fits (p : Panel) : Bool :=
  let n := p.coeffs.length
  decide (p.lo < p.hi ∧ 0 < n ∧ p.coeffs.sum * 2^n +
    8 * p.majorant * 10000000000000000000 ≤ 2400000 * 2^n)

def check (a : Nat) : List Panel → Bool
  | [] => a == 2600
  | p :: rest => (p.lo == a) && fits p && check p.hi rest

end VortexM2.TracePanel
