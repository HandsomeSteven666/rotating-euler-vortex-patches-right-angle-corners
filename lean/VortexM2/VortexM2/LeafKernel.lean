import VortexM2.LeafData

/- Integer data and functions generated from the checked modules by tools/leaf_source.py. -/
namespace VortexM2.Leaf
noncomputable section

open Fine (scale)

namespace LogFit

inductive Block | small | left | right | middle | far

open Block

def powerLog (e : Int) (i : Fin 32) : Int := e * logTwo + read 0 i

def logCode (c : Block) (k : Nat) (i : Fin 32) : Int := match c with
  | small => powerLog ((k:Int)-48) i
  | left => -(read (47+(48-k)) i : Int)
  | right => read (48-k) i
  | middle => powerLog ((k:Int)+1) i
  | far => powerLog ((k:Int)+3) i

def divisor (z : Nat) (l : Int) := ((scale:Int)^2 - z*l).toNat

def shiftCode (z : Nat) (l : Int) : Nat := z * scale^2 / divisor z l + 1

def input (j : Nat) (c : Block) (k : Nat) (i : Fin 32) :=
  shiftCode (Fine.zi j) (logCode c k i)

end LogFit

namespace FastQ

def unit : Nat := 2^232

def offset (u : Nat) := unit * Fine.scale / (Fine.scale-u)

def packed (e : List Nat) (j : Nat) := e.getD (j / 16) 0 >>> (352 * (j % 16))

def midpoint (e : List Nat) (j : Nat) := packed e j % 2^240

end FastQ

open LogFit (Block)

namespace Polar

def grid : Nat := scale * 2^48

def radix : Nat := grid * FastQ.unit

def width (b : Block) (k : Nat) : Nat := match b with
  | .middle => 2^(49+k)
  | .far => 2^(51+k)
  | _ => 2^k

def loc (b : Block) (k : Nat) (i : Fin 32) : Int :=
  let y := width b k * (scale + Fine.xi i)
  match b with
  | .left => (grid:Int) - y
  | .right => (grid:Int) + y
  | _ => y

def locate (n : Nat) : Nat → Nat → Nat
  | 0, k => k
  | s+1, k =>
    let m := k + 2^s
    if 2^m ≤ n then locate n s m else locate n s k

def stride : Int := 2^1384

def digit (ds : List Nat) (t : Nat) : Int :=
  ((((ds.getD (t/16) 0) >>> (128*(t%16))) % 2^128:Nat):Int) - 2^127

end Polar

namespace Straight

open Polar (logBase angBase)

def logSmall (a b : Nat) :=
  Nat.div (Nat.mul (plus (Nat.mul a a) (Nat.mul b b)) (Nat.mul 2 a)) b

def angSmall (a b : Nat) :=
  Nat.div (Nat.mul (minus (Nat.mul a a) (Nat.mul b b)) a) b

def logUnit (a b : Nat) :=
  let u := Nat.mul 256 a
  let i := Nat.div u b
  let v := Nat.mul i b
  Nat.add (logBase i) (logSmall (Nat.sub u v) (Nat.add (Nat.add (Nat.mul 512 b) u) v))

def angUnit (a b : Nat) :=
  let u := Nat.mul 256 a
  let i := Nat.div u b
  Nat.add (angBase i) (angSmall (Nat.sub u (Nat.mul i b))
    (Nat.add (Nat.mul 256 b) (Nat.mul i a)))

def atan (a b : Nat) :=
  if a ≤ b then angUnit a b else Nat.sub (Nat.mul 2 (angBase 256)) (angUnit b a)

def logNat (n : Nat) :=
  let l := Polar.locate n 12 0
  let t := Nat.pow 2 l
  Nat.add (Nat.mul l LogFit.logTwo) (logUnit (Nat.sub n t) t)

def atom (a x : Nat) := Nat.add
  (Nat.mul x (logNat (Nat.add (Nat.mul a a) (Nat.mul x x))))
  (Nat.mul (Nat.mul 2 a) (atan x a))

def signed (a x : Int) : Int :=
  if x < 0 then -(atom a.natAbs x.natAbs : Int) else atom a.natAbs x.natAbs

def tail (n : Nat) : Int :=
  (logNat (Nat.add (Nat.mul FastQ.unit FastQ.unit) (Nat.mul n n)):Int) -
    (464 * LogFit.logTwo : Nat)

def line (a p h : Int) := signed a (h-p) - signed a (-p)

def kernel (p u h : Int) (q : Nat) : Int :=
  2*signed u h - line (u-Polar.radix) p h - line (u+Polar.radix) p h - 2*p*tail q

def piece (f : Nat → Nat → Nat) (e : List Nat) (j : Nat) (b : Block) (k : Nat) (i : Fin 32) :=
  let v := Nat.mul 48 (LogFit.input j b k i)
  let o := FastQ.offset v
  let n := Nat.sub (f v o) o
  let u := Polar.loc b k i
  ((Nat.mul (Fine.wi i) (Polar.width b k):Nat):Int) *
    kernel (Polar.grid * FastQ.midpoint e j) (u * FastQ.unit) (u * n) n

def tile (f : Nat → Nat → Nat) (e : List Nat) (j r : Nat) : Int :=
  let panel := fun b k => ((List.finRange 32).map (fun i => piece f e j b k i)).sum
  if r < 47 then panel .small r else
  if r < 94 then panel .left (r-47) else
  if r < 142 then panel .right (r-94) else
  if r < 144 then panel .middle (r-142) else
  panel .far (r-144)

def triple (f : Nat → Nat → Nat) (e : List Nat) (j t : Nat) : Int :=
  tile f e j (3*t) + tile f e j (3*t+1) + tile f e j (3*t+2)

end Straight

def accepted (f : Nat → Nat → Nat) (e : List Nat) (j : Nat) (ds : List Nat) (t : Nat) : Prop :=
  (Straight.triple f e j t - Polar.digit ds t * Polar.stride).natAbs ≤ 2^1384

instance (f : Nat → Nat → Nat) (e : List Nat) (j : Nat) (ds : List Nat) (t : Nat) :
    Decidable (accepted f e j ds t) := by unfold accepted; infer_instance

def Prefix (p : Nat → Prop) (n : Nat) := ∀ t < n, p t

theorem nil (p : Nat → Prop) : Prefix p 0 := by
  intro t h
  exact (Nat.not_lt_zero _ h).elim

theorem extend {p : Nat → Prop} {n : Nat} (hp : Prefix p n) (he : p n) :
    Prefix p (n+1) := by
  intro t ht
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | h
  · exact he
  · exact hp _ h

end
end VortexM2.Leaf
