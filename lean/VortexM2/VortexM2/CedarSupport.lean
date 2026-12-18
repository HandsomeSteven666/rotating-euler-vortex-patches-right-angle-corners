import VortexM2.OakFinish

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

/-- A width of w stores the x degree in the low coordinate. Zero cells are padding. -/
def Fits (w d : ℕ) : ℕ → Poly → Prop
  | _, [] => True
  | i, a::p => (a ≠ 0 → i%w ≤ d) ∧ Fits w d (i+1) p

def point (w : ℕ) (Z W : ℂ) (i : ℕ) := Z^(i%w)*W^(i/w)

def eval (w : ℕ) (Z W : ℂ) : ℕ → Poly → ℂ
  | _, [] => 0
  | i, a::p => (a:ℂ)*point w Z W i+eval w Z W (i+1) p

theorem no_carry (hi : i%w+j%w < w) :
    (i+j)%w = i%w+j%w ∧ (i+j)/w = i/w+j/w := by
  have hw : 0 < w := by omega
  have h : i+j = i%w+j%w+w*(i/w+j/w) := by
    rw [mul_add,add_add_add_comm,Nat.mod_add_div,Nat.mod_add_div]
  rw [h,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hw,
    Nat.mod_eq_of_lt hi,Nat.div_eq_of_lt hi,zero_add]
  exact ⟨rfl,rfl⟩

theorem point_add (hi : i%w+j%w < w) (Z W : ℂ) :
    point w Z W (i+j) = point w Z W i*point w Z W j := by
  obtain ⟨hl,hr⟩ := no_carry hi
  rw [point,point,point,hl,hr,pow_add,pow_add]
  ring

theorem point_norm (i w : ℕ) (hz : ‖Z‖ = 1) (hw : ‖W‖ = 1) :
    ‖point w Z W i‖ = 1 := by
  rw [point,norm_mul,norm_pow,norm_pow,hz,hw,one_pow,one_pow,mul_one]

theorem bound (i w : ℕ) (p : Poly) (hz : ‖Z‖ = 1) (hw : ‖W‖ = 1) :
    ‖eval w Z W i p‖ ≤ (mass p:ℝ) := by
  induction p generalizing i with
  | nil => simp [eval,mass]
  | cons a p ih =>
    rw [eval,mass,Int.cast_add,Int.cast_natCast,Int.cast_natAbs,Int.cast_abs]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih _))
    rw [norm_mul,point_norm i w hz hw,mul_one]
    simp

theorem Fits.mono (hf : Fits w a i p) (h : a ≤ b) : Fits w b i p := by
  induction p generalizing i with
  | nil => trivial
  | cons l p ih =>
    rw [Fits] at hf ⊢
    exact ⟨fun h₁ => (hf.1 h₁).trans h,ih hf.2⟩

theorem fits_add (hp : Fits w a i p) (hq : Fits w a i q) :
    Fits w a i (add p q) := by
  induction p generalizing q i with
  | nil => simpa only [add] using hq
  | cons l p ih =>
    cases q with
    | nil => simpa only [add] using hp
    | cons r q =>
      rw [Fits] at hp hq
      rw [add,Fits]
      refine ⟨?_,ih hp.2 hq.2⟩
      intro he
      by_cases hl : l = 0
      · exact hq.1 (by simpa [hl] using he)
      exact hp.1 hl

theorem fits_scale (hp : Fits w a i p) (l : ℤ) : Fits w a i (mul l p) := by
  induction p generalizing i with
  | nil => trivial
  | cons r p ih =>
    rw [Fits] at hp
    rw [show mul l (r::p) = l*r::mul l p from rfl,Fits]
    exact ⟨fun he => hp.1 (right_ne_zero_of_mul he),ih hp.2⟩

end
end VortexM2.Cedar
