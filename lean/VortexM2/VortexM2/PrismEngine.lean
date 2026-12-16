import VortexM2.PrismLog
import VortexM2.RidgeEngine

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Ridge (prec Box corner)

def near (a b u v : ℕ) := max (a-v) (u-b)
def far (a b u v : ℕ) := max (b-u) (v-a)

def bottom (D S : Box) :=
  min (min (corner D.u S.u) (corner D.u S.v)) (min (corner D.v S.u) (corner D.v S.v))
def top (D S : Box) :=
  max (max (corner D.u S.u) (corner D.u S.v)) (max (corner D.v S.u) (corner D.v S.v))

def valley (D S : Box) := (prec * near D.a D.b S.a S.b)^2 / (2*D.b*S.b)
def peak (D S : Box) := 1+(prec * far D.a D.b S.a S.b)^2 / (2*D.a*S.a)

def prod (T K A : ℕ) := T*(T+2*K) + (prec*A)^2

def lower (D S : Box) (l : ℕ) :=
  let t := valley D S
  let k := bottom D S
  max (prod t k (near D.u D.v S.u S.v)) (l*max l (2*(t+k)-l))

def upper (D S : Box) (h : ℕ) :=
  let t := peak D S
  let k := top D S
  max (prod t k (far D.u D.v S.u S.v)) (h*max h (2*(t+k)))

def clip (m : ℕ) := if m = 2 then 5368189474865477 else 5497026022262248884
def sample (m i : ℕ) : Box :=
  if i = 2 then ⟨0,2000,999800000000,prec,999800000000,prec⟩ else Ridge.box m i

def start (i : ℕ) := if i = 2 then 0 else i^3
def length (i : ℕ) := start (i+1) - start i

def low (m i j : ℕ) := lower (sample m i) (sample m j) (clip m)
def high (m i j : ℕ) := upper (sample m i) (sample m j) (clip m+1)
def span (m i j : ℕ) := logNat (high m i j) + 8192 - logNat (low m i j)

def total (m i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total m i n + length (n+2)*span m i (n+2)

def width (m i : ℕ) := total m i 126

def norm (m i j : ℕ) := max (logNat (prec^4)+4096-logNat (low m i j))
  (logNat (high m i j)+4096-logNat (prec^4))

def charge (m i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => charge m i n + length (n+2)*norm m i (n+2)

def meanWidth (m : ℕ) := if m = 2 then 135 else 84
def meanNorm (m : ℕ) := if m = 2 then 402 else 310

def pass (m i : ℕ) :=
  decide (100 * width m i ≤ meanWidth m * 128^3 * unit) &&
  decide (100 * charge m i 126 ≤ meanNorm m * 128^3 * unit)

def Block (m a n : ℕ) := ∀ i : Fin n, pass m (a+i.val) = true
instance (m a n : ℕ) : Decidable (Block m a n) := by unfold Block;infer_instance

end
end VortexM2.Prism
