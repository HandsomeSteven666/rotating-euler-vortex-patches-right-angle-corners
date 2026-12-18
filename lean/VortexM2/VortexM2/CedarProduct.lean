import VortexM2.CedarShift

open Set hiding prod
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

theorem fits_zero (w a i : ℕ) (p : Poly) : Fits w a i (mul 0 p) := by
  induction p generalizing i with
  | nil => trivial
  | cons r p ih =>
    rw [show mul 0 (r::p) = 0*r::mul 0 p from rfl,zero_mul,Fits]
    exact ⟨fun h => (h rfl).elim,ih _⟩

theorem fits_prod (hp : Fits w a i p) (hq : Fits w b j q) (hu : a+b < w) :
    Fits w (a+b) (i+j) (prod p q) := by
  induction q generalizing j with
  | nil => trivial
  | cons l q ih =>
    rw [Fits] at hq
    rw [prod]
    apply fits_add
    · by_cases hl : l = 0
      · rw [hl];exact fits_zero _ _ _ _
      exact fits_scale (fits_shift hp (hq.1 hl) hu) _
    rw [Fits]
    exact ⟨fun h => (h rfl).elim,ih hq.2⟩

theorem eval_prod (hp : Fits w a i p) (hq : Fits w b j q) (hu : a+b < w) (Z W : ℂ) :
    eval w Z W (i+j) (prod p q) = eval w Z W i p*eval w Z W j q := by
  induction q generalizing j with
  | nil => simp [prod,eval]
  | cons l q ih =>
    rw [Fits] at hq
    rw [prod,eval_add,eval_scale,eval,eval,Int.cast_zero,zero_mul,zero_add,Nat.add_assoc i j 1,ih hq.2]
    by_cases hl : l = 0
    · simp [hl]
    rw [eval_shift hp (hq.1 hl) hu]
    ring

theorem place_index (ha : a < w) (b : ℕ) :
    (a+w*b)%w = a ∧ (a+w*b)/w = b := by
  have hw : 0 < w := by omega
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hw,Nat.mod_eq_of_lt ha,
    Nat.div_eq_of_lt ha,zero_add]
  exact ⟨rfl,rfl⟩

theorem point_place (ha : a < w) (b : ℕ) (Z W : ℂ) :
    point w Z W (a+w*b) = Z^a*W^b := by
  rw [point,(place_index ha b).1,(place_index ha b).2]

end
end VortexM2.Cedar
