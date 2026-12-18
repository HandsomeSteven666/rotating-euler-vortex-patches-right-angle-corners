import VortexM2.SorbusAttach

open Filter Set
namespace VortexM2.Sorbus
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

open Ulmus (mix powerSum)
open Acer (moment)
open Prunus (tableAt liftP rateP slope valueB Within)
variable {B₀ B₁ : ℕ → ℂ} {δ ε : ℝ}

theorem movement (hp : Profile m F M) (hd : Ulmus.window d) (p : Bool) :
    ‖shift m F d p‖ ≤ 3 := by
  have h := Lime.near hp hd.full.phase p
  have he := (hd.ratio hp.order.1).1
  rw [Ulmus.gap hp hd,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,mul_comm] at h
  exact le_of_mul_le_mul_right h he

theorem moments (hp : Profile m F M) (hd : Ulmus.window d) (n : ℕ) :
    ‖moment n (Maple.vector m F d)‖ ≤ 2*3^n := by
  rw [moment,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_pow]
  · exact pow_le_pow_left₀ (norm_nonneg _) (movement hp hd false) _
  exact pow_le_pow_left₀ (norm_nonneg _) (movement hp hd true) _

theorem scaled (hp : Profile m F M) (hd : Ulmus.window d) (n : ℕ) :
    ‖(↑(d/m:ℝ):ℂ)^(n+1)*moment (n+2) (Maple.vector m F d)‖ ≤
      (d/m)*(1/5000)^n*(2*3^(n+2)) := by
  have h := hd.ratio hp.order.1
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.1,pow_succ']
  have hn := h.1
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le h.2 _) hn.le)
    (moments hp hd _) (norm_nonneg _) (by positivity)

theorem coefficients (h : Within B₀ B₁ δ) (hd : 0 ≤ δ) :
    let C := fun n => B₀ n-B₁ n
    ‖C 1-C 0/2‖ ≤ 36*δ ∧ ‖(2*C 1+C 2)/3‖ ≤ 64*δ ∧
    ‖C 2/4+C 3/6‖ ≤ 118*δ ∧ ‖2*C 3/15+C 4/10‖ ≤ 274*δ ∧
    ‖C 4/12+C 5/15‖ ≤ 718*δ := by
  dsimp only
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  have h₄ := h 4 (by decide)
  have h₅ := h 5 (by decide)
  refine ⟨(norm_sub_le _ _).trans ?_,?_,(norm_add_le _ _).trans ?_,
    (norm_add_le _ _).trans ?_,(norm_add_le _ _).trans ?_⟩
  · rw [norm_div,Complex.norm_ofNat]
    linarith only [h₀,h₁]
  · rw [norm_div,Complex.norm_ofNat]
    refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)).trans ?_
    rw [norm_mul,Complex.norm_ofNat]
    linarith only [h₁,h₂]
  all_goals simp only [norm_div,norm_mul,Complex.norm_ofNat]
  all_goals linarith only [hd,h₂,h₃,h₄,h₅]

end
end VortexM2.Sorbus
