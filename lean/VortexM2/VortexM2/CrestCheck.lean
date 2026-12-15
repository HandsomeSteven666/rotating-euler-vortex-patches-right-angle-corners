import VortexM2.CrestCodes

open Set MeasureTheory
namespace VortexM2.Crest
open Ridge BInt
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)

def series (w : BInt) : List BInt → BInt → BInt → BInt × Bool
  | [], _, _ => (zero, true)
  | c::cs, a, b =>
    let f := (w.mul b).sub a
    let r := series w cs b f
    ((c.mul a).add r.1,
      mulSafeB w b && subSafeB (w.mul b) a && mulSafeB c a && addSafeB (c.mul a) r.1 && r.2)

def evaluate (cs : List BInt) (i : ℕ) : BInt × Bool :=
  let u := zm i
  let p := series (twoB.mul u) cs one u
  let v := (zi i).mul p.1
  let q := one.sub v
  ((amp i).mul q, mulSafeB twoB u && p.2 && mulSafeB (zi i) p.1 &&
    subSafeB one v && mulSafeB (amp i) q)

def pad := BScale / 5000 + 1
def wide (cs : List BInt) (i : ℕ) := (evaluate cs i).1.widen pad

def near (v : BInt) (n r : ℕ) :=
  decide (n*BScale + BBias*prec ≤ v.lo*prec + r*BScale) &&
  decide (v.hi*prec ≤ (n+r)*BScale + BBias*prec)

def trig (i : ℕ) :=
  mulSafeB piB (frac i) && cosRangeOk (point i) && subSafeB one (cosB (point i)) &&
    near (one.sub (cosB (point i))) (angle i) 100

def expo (v : BInt) (n : ℕ) :=
  negSafeB v && expRangeOk v.neg && near (expB v.neg) n 300000000

def profile (cs : List BInt) (table i : ℕ) :=
  (evaluate cs i).2 && decide (pad ≤ (evaluate cs i).1.lo) &&
    expo (wide cs i) (readAt table i)

def w3 (i : ℕ) :=
  let q := wide coeff3 i
  mulSafeB twoB q && divNatSafeB (twoB.mul q) 3 &&
    expo ((twoB.mul q).divNat 3) (readAt weightThree i)

def test (i : ℕ) :=
  setup i && trig i && profile coeff2 expTwo i && profile coeff3 expThree i && w3 i

def Group (n k : ℕ) : Prop := ∀ i : Fin k, test (n+i.val) = true
instance (n k : ℕ) : Decidable (Group n k) := by unfold Group; infer_instance

end
end VortexM2.Crest
