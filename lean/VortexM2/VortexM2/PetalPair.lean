import VortexM2.PetalBase

open Filter Set
namespace VortexM2.Petal
noncomputable section
open Sector
open Stem (coeff frequency unit)
open Wall (Poly)
open Bud (angle approx scalar scalar_ok)
open Frond (Pair Represents time)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {q₁ q₂ : Pair} {f g : ℝ → ℂ}

def sub (u v : Pair) : Pair :=
  ⟨Block.plus field u.re (v.re.scale (-1)),Block.plus field u.im (v.im.scale (-1))⟩
def mul (u : Pair) (l : ℤ) : Pair := ⟨u.re.scale l,u.im.scale l⟩
def realMul (p : Block) (u : Pair) : Pair := ⟨p.times u.re,p.times u.im⟩
def bounded (q : Pair) (n k : ℕ) := Block.test field n k q.re && Block.test field n k q.im

theorem sub_ok (hu : Represents q₁ a f) (hv : Represents q₂ a g) :
    Represents (sub q₁ q₂) a (fun x => f x-g x) := by
  constructor
  · apply (hu.re.plus (hv.re.scale (-1))).congr
    intro x
    rw [Complex.sub_re]
    push_cast
    ring
  · apply (hu.im.plus (hv.im.scale (-1))).congr
    intro x
    rw [Complex.sub_im]
    push_cast
    ring

theorem mul_ok (hu : Represents q₁ a f) (l : ℤ) :
    Represents (mul q₁ l) (l*a) f := by
  constructor
  · apply (hu.re.scale l).congr
    intro x
    ring
  · apply (hu.im.scale l).congr
    intro x
    ring

theorem realMul_ok {p₀ : Block} (hp : Exact field p₀ (fun x => b*P x))
    (hu : Represents q₁ a f) :
    Represents (realMul p₀ q₁) (b*a) (fun x => (P x:ℂ)*f x) := by
  constructor
  · apply (hp.times hu.re).congr
    intro x
    rw [Complex.re_ofReal_mul]
    ring
  · apply (hp.times hu.im).congr
    intro x
    rw [Complex.im_ofReal_mul]
    ring

theorem packed (hu : Represents q₁ a f) (ha : 0 ≤ a) (ht : bounded q₁ n k = true)
    (hx : x ∈ Icc (-1:ℝ) 1) : a*‖f x‖ ≤ 2*n*k := by
  rw [bounded,Bool.and_eq_true] at ht
  have hr := hu.re.bound ht.1 hx
  have hi := hu.im.bound ht.2 hx
  rw [abs_mul,abs_of_nonneg ha] at hr hi
  refine (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) ha).trans ?_
  linarith only [hr,hi]

theorem absolute {p₀ : Block} (hp : Exact field p₀ P) (hx : x ∈ Icc (-1:ℝ) 1) :
    |P x| ≤ (p₀.cost:ℝ) := by
  obtain ⟨p,_,hm,hv⟩ := hp
  obtain ⟨z,hz⟩ := Frond.circle hx
  have he := Frond.value_bound p hz.norm
  rw [hv x z hz,norm_mul,norm_pow,hz.norm,one_pow,one_mul,Complex.norm_real,
    Real.norm_eq_abs] at he
  exact he.trans (by exact_mod_cast hm)

theorem max_norm (hu : Represents q₁ a f) (ha : 0 ≤ a) (hx : x ∈ Icc (-1:ℝ) 1) :
    a*‖f x‖ ≤ ((q₁.re.cost+q₁.im.cost:ℤ):ℝ) := by
  have hr := absolute hu.re hx
  have hi := absolute hu.im hx
  rw [abs_mul,abs_of_nonneg ha] at hr hi
  refine (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) ha).trans ?_
  rw [Int.cast_add,mul_add]
  exact add_le_add hr hi

end
end VortexM2.Petal
