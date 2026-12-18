import VortexM2.AcerPrice

open Filter Set
namespace VortexM2.Acer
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

open Aspen (linear)
open BoundaryLog (Small ratio series piece)
open Lens (root)
variable {c₀ c₁ ω D C U₀ T₀ W₀ A₀ R₀ V₀ : ℂ}

def initial (ω : ℂ) := (conj ω-1)⁻¹
def denom (ω : ℂ) (h : ℝ) (V : ℂ) := conj ω*(1+(h:ℂ)*V)-1
def velocity (ω : ℂ) := -(conj ω*linear 1*initial ω^2)

theorem separated (hω : ‖ω‖ = 1) (hl : ω.re ≤ 0) : 4/3 ≤ ‖conj ω-1‖ := by
  have hi := congrArg (fun x : ℝ => x^2) hω
  dsimp only at hi
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at hi
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  norm_num [Complex.sub_re,Complex.sub_im] at *
  nlinarith only [hi,hl]

theorem initial_bound (hω : ‖ω‖ = 1) (hl : ω.re ≤ 0) : ‖initial ω‖ ≤ 3/4 := by
  rw [initial,norm_inv,← one_div]
  exact (one_div_le_one_div_of_le (by norm_num) (separated hω hl)).trans (by norm_num)

theorem not_zero (hω : ‖ω‖ = 1) (hl : ω.re ≤ 0) : conj ω-1 ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (separated hω hl))

theorem initial_eq (hω : ‖ω‖ = 1) (hl : ω.re ≤ 0) :
    (conj ω-1)*initial ω = 1 := mul_inv_cancel₀ (not_zero hω hl)

theorem base (hm : m ∈ Icc 2 3) (hk : k ∈ Ico 1 m) : (root m k).re ≤ 0 := by
  rw [Lens.root_eq]
  exact Elm.other_side hm hk ⟨le_rfl,by positivity⟩

theorem relation (hp : Profile m F M) (hs : band s) (hk : k ∈ Ico 1 m) :
    let v := Maple.vector m F s
    let Q := quotient m k F s
    denom (root m k) (s/m) v * Q = 1 ∧ ‖Q‖ ≤ 1 := by
  have hh := Elm.separated (Ash.direction_norm m k s) (quadrant hp.order hk hs)
    (show 0 ≤ rad m (F s) from (Real.exp_pos _).le)
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le hh)
  have h : (rad m (F s):ℂ)-Clover.direction m k s =
      Clover.direction m k s*denom (root m k) (s/m) (Maple.vector m F s) := by
    rw [denom,mul_sub,mul_one,Ash.rebuild hp.order.1 hs.1,Ash.direction_eq]
    congr 1
    rw [show ∀ a b c d : ℂ, a*b*(c*d)=a*c*(b*d) by intros;ring,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Lens.root_norm,one_pow,Complex.ofReal_one,one_mul,Maple.recover]
  dsimp only [quotient]
  constructor
  · rw [← mul_div_assoc,mul_comm,← h,div_self hn]
  rw [norm_div,Ash.direction_norm]
  exact div_le_self zero_le_one hh

end
end VortexM2.Acer
