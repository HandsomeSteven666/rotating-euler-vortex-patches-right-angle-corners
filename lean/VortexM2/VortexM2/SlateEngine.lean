/-! Integer checker for the fourth-order grid. This file only uses Lean's core.
The analytic error bounds and correctness of the packed operations are proved separately. -/
namespace VortexM2.Slate

def wheel : Nat := 1264186479661544035463912769598276707751175517062774009090555423347827660431007905466826052941626194901175616454095541200138352004909547153899127145503927655222439806655498130289444092956658776103918369932673423446698696119277922085600971287019373543855990392787695468960482293128166381977350308630704504817905124947052688204080725897539476503721774369115573120853918299797998417406496272858547476561785742630080518712504996151299357169044624988705405670141441984734754482478719407938427781373501215519221571195844233691995595872423178253158967284835380642593721140043714567352497360947967690400588790885947772080180505912445743263728947885144444374143289658951910753110552426617094558980518312849073593194942332551464315335246391767789842200428884049400474512419855327437981386427696180066876447904696012567391655759283571199786523851722663275018861961191519079314030431072776373228639714245762987323115747930154142430579200
def sineInt (i : Nat) : Int := ((wheel >>> (32*(i%96))) % 4294967296 : Nat) - (1000000000:Int)

def fracTab : Nat := 25735099046854274722990312750910864123278336689404700715588851154915636492317652967634752805795795237375778889920022797720621467433961130707326437801687816176628524375861878467941317979977000587945345549340054476586152540597840420930989474773216195641110262774687694970549204767273229370312445089521272767485074145934415200532856257254329918950180020028004294685868666595935905029259788831968302387136553320394608637382309246952289449178029862085913146176796499125956524076126456254699369405647489548240592211812603389610658882597780307710385247763621644350020359725246084478785931898482309495519045952869697894338905620121958841597015897483632557800532302816932151329716507907280531683901642967008237542557909220280945152
def intTab : Nat := 19595533251754250989409447960400062838222166230702433961418346464961911362107510460879923208104639387794567727145268450554200700830981183682244555937711174166122604692887003037436591417436957431966648832
def extract (T i : Nat) := (T >>> (32*i)) % 4294967296

def expInt (n : Nat) := extract intTab (n/75) * extract fracTab (n%75) / 1000000000

def code (b m n : Nat) := m + 2*n*((b-m)+(m-b))
def damp (b m n : Nat) := expInt (code b m n) / n^2

abbrev scale : Int := 75000000000000000000
def tilt (m : Nat) : Int := 2*((m:Int)-(min 25 m:Nat)-(min 40 m:Nat))
def lin (m : Nat) : Int := 130900000 * (expInt m:Int) * tilt m

abbrev bias : Int := 256*scale
abbrev ceiling : Int := 512*scale
abbrev limit : Int := 180*bias-405000000000000000000

/-- Fixed-length little-endian words. 84 bits leave headroom for the final sum. -/
def radix : Nat := 2^84
def highBit : Nat := 2^83
def ones : Nat := (radix ^ 91 - 1)/(radix - 1)
def flags : Nat := highBit * ones

def evaluate (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => evaluate f n + f n * ((radix:Int)^n)

def addUp (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => addUp f n + f (n+1)

/-- Force an index to a numeral before looking up a shared expression. -/
def lookup {α : Type} (f : Nat → α) (k : Nat) : α := Nat.casesOn k (f 0) (fun i => f (i+1))

theorem lookup_eq {α : Type} (f : Nat → α) (k : Nat) : lookup f k = f k := by cases k <;> rfl

def exps (d n : Nat) := evaluate (fun m => (damp d m n:Int)) 91
def column (d z : Nat) := addUp (fun n => sineInt (n*z) * lookup (exps d) n) 24
def side (d i k : Nat) := lookup (column d) ((k+i)%96) + lookup (column d) ((k+96-i)%96)
def wing (d i k : Nat) := (50*scale*(ones:Int) + 75*side d i k).toNat
def center (k : Nat) := (156*scale*(ones:Int) + (48-(k:Int))*evaluate lin 91 -
  75*(side 90 48 k + side 0 0 k)).toNat

def entry (i j k : Nat) := lookup center k + lookup (wing 25 i) k + lookup (wing 40 j) k

def vmax (x y : Nat) :=
  let mark := (x+flags-y) &&& flags
  let mask := mark - (mark >>> 83)
  y + (x &&& mask) - (y &&& mask)

def peak (F : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => F a
  | n+1 => vmax (peak F a n) (F (a+n+1))

def adjacentSum (x : Nat) := x + x/radix

def band (F : Nat → Nat) (a b l u : Nat) :=
  adjacentSum (peak F a (b-a)) &&& (radix^u - radix^l)

def packedTotal (i j : Nat) :=
  let F := entry i j
  (band F 0 i 0 25 + band F i j 25 40 + band F j 48 40 90) % (radix-1)

def goodPair (i j : Nat) : Bool := packedTotal i j ≤ limit.toNat

def Block (a u : Nat) : Prop :=
  ∀ i : Fin (u-a), ∀ j : Fin (49-(a+i.val)), goodPair (a+i.val) (a+i.val+j.val) = true

instance (a u : Nat) : Decidable (Block a u) := by unfold Block;infer_instance

end VortexM2.Slate
