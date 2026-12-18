import VortexM2.CedarSupport

open Set
namespace VortexM2.Cedar
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y : ℝ} {Z W X Y : ℂ}

theorem eval_add (w i : ℕ) (Z W : ℂ) (p q : Poly) :
    eval w Z W i (add p q) = eval w Z W i p+eval w Z W i q := by
  induction p generalizing i q with
  | nil => simp [eval,add]
  | cons a p ih =>
    cases q with
    | nil => simp [eval,add]
    | cons b q =>
      rw [add,eval,eval,eval,ih,Int.cast_add]
      ring

theorem eval_scale (w i : ℕ) (Z W : ℂ) (l : ℤ) (p : Poly) :
    eval w Z W i (mul l p) = l*eval w Z W i p := by
  induction p generalizing i with
  | nil => simp [mul,eval]
  | cons r p ih =>
    rw [show mul l (r::p) = l*r::mul l p from rfl,eval,eval,ih,Int.cast_mul]
    ring

theorem fits_shift (hp : Fits w a i p) (hj : j%w ≤ b) (hu : a+b < w) :
    Fits w (a+b) (i+j) p := by
  induction p generalizing i with
  | nil => trivial
  | cons l p ih =>
    rw [Fits] at hp ⊢
    refine ⟨?_,?_⟩
    · intro hl
      have he := Nat.add_le_add (hp.1 hl) hj
      rw [(no_carry (he.trans_lt hu)).1]
      exact he
    rw [show i+j+1 = i+1+j by omega]
    exact ih hp.2

theorem eval_shift (hp : Fits w a i p) (hj : j%w ≤ b) (hu : a+b < w) (Z W : ℂ) :
    eval w Z W (i+j) p = eval w Z W i p*point w Z W j := by
  induction p generalizing i with
  | nil => simp [eval]
  | cons l p ih =>
    rw [Fits] at hp
    rw [eval,eval,show i+j+1 = i+1+j by omega,ih hp.2]
    by_cases hl : l = 0
    · simp [hl]
    rw [point_add ((Nat.add_le_add (hp.1 hl) hj).trans_lt hu)]
    ring

theorem fits_delay (n : ℕ) (hf : Fits w a (i+n) p) : Fits w a i (delay n p) := by
  induction n generalizing i with
  | zero => exact hf
  | succ n ih =>
    rw [delay,Fits]
    refine ⟨fun h => (h rfl).elim,ih ?_⟩
    rwa [show i+1+n = i+(n+1) by omega]

theorem eval_delay (w i n : ℕ) (Z W : ℂ) (p : Poly) :
    eval w Z W i (delay n p) = eval w Z W (i+n) p := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [delay,eval,Int.cast_zero,zero_mul,zero_add,ih,show i+1+n = i+(n+1) by omega]

end
end VortexM2.Cedar
