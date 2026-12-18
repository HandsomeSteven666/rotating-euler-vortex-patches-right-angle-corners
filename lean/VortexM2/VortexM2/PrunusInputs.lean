import VortexM2.PrunusCheck

open Filter Set
namespace VortexM2.Prunus
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Frond (Pair Represents)
open Petal (sub bounded mul sub_ok mul_ok)
open Ilex (add add_ok number number_ok int_ok)
open Bud (scalar scalar_ok)
open Cassis (Vector)
open Polynomial (derivative)
variable {q₁ q₂ : Pair} {f g : ℝ → ℂ}

open Ulmus (D₃)
def valueA (m : ℕ) (tip : Bool) (x : ℝ) :=
  if tip then (1:ℂ) else 1+(Salix.data m).u.eval x
def valueB (m : ℕ) (tip : Bool) (x : ℝ) (n : ℕ) :=
  if tip then liftP (tableAt m n) 1 else slope (tableAt m n) x

theorem unit_ok : Represents unit (2^121) (fun _ => 1) :=
  number_ok (by norm_num) (by norm_num)
theorem null_ok : Represents nullCode (2^105) (fun _ => 0) :=
  number_ok (by norm_num) (by norm_num)
theorem axis_ok (m : ℕ) (p : Bool) : Represents (axis m p) (2^121) (valueA m p) := by
  cases p
  · exact Salix.plus_ok _
  exact unit_ok

theorem b_ok (m : ℕ) (p : Bool) (n : ℕ) :
    Represents (bCode m p n) (2^105) (fun x => valueB m p x n) := by
  cases p
  · exact code_ok _
  exact finish_ok _

theorem raise_ok (hu : Represents q₁ a f) (k : ℕ) :
    Represents (mul q₁ (2^k)) (2^k*a) f := by
  simpa only [Int.cast_pow,Int.cast_ofNat] using mul_ok hu (2^k)

def target (m : ℕ) (z : ℂ) := if m = 2 then conj z else -conj z
theorem sign_ok (m : ℕ) (h : Represents q₁ a f) :
    Represents (sign m q₁) a (fun x => target m (f x)) := by
  unfold sign target
  by_cases hm : m = 2
  · simp only [if_pos hm]
    exact conj_ok h
  simp only [if_neg hm]
  simpa only [Int.cast_neg,Int.cast_one,neg_one_mul] using int_ok (conj_ok h) (-1)

variable {q : Pair} {v : ℕ → Pair} {A₁ : ℝ → ℂ} {B₁ : ℝ → ℕ → ℂ}

theorem start_ok (m : ℕ) (a₀ : Represents q (2^121) A₁)
    (b₀ : ∀ n, Represents (v n) (2^105) (fun x => B₁ x n)) :
    Represents (startCode m q v) (2^226)
      (fun x => A₁ x*B₁ x 0-target m (A₁ x)) := by
  have h := raise_ok (sign_ok m a₀) 105
  rw [show (2:ℝ)^105*2^121 = 2^121*2^105 by ring] at h
  rw [show (2:ℝ)^226 = 2^121*2^105 by norm_num]
  exact sub_ok (a₀.times (b₀ 0)) h

theorem two_ok (a₀ : Represents q (2^121) A₁)
    (b₀ : ∀ n, Represents (v n) (2^105) (fun x => B₁ x n)) (n : ℕ) :
    Represents (twoCode q v n) (2^226)
      (fun x => (A₁ x+1)*B₁ x (n+1)+B₁ x n) := by
  rw [show (2:ℝ)^226 = 2^121*2^105 by norm_num]
  exact add_ok ((add_ok a₀ unit_ok).times (b₀ _)) (raise_ok (b₀ _) 121)

theorem denom_ok (a₀ : Represents q (2^121) A₁) :
    Represents (denom q) (2^121*2^121) (fun x => D₃ (A₁ x)) := by
  apply Ilex.repack (add_ok (a₀.times a₀) (raise_ok (add_ok a₀ unit_ok) 121))
  intro x
  rw [D₃]
  ring

end
end VortexM2.Prunus
