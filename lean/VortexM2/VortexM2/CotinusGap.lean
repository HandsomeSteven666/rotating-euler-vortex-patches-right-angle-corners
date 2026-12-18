import VortexM2.CotinusWindow

open Filter Set
namespace VortexM2.Cotinus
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

open BoundaryLog (Small ratio series piece)
open Ulmus (amplitude powerSum)
open Acer (quotient moment)
variable {c₀ c₁ ω D C U₀ T₀ W₀ A₀ R₀ V₀ : ℂ}

theorem quadrant (hm : m ∈ Icc 2 3) (hk : k ∈ Ico 1 m) (hs : s ∈ Ioc 0 Real.pi) :
    (Clover.direction m k s).re ≤ 1/2 := by
  have hp : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
  have hn : 0 < (m:ℝ) := by linarith only [hp]
  have hu : 6*(k:ℝ)+3 ≤ 5*m := by
    exact_mod_cast (show 6*k+3 ≤ 5*m by obtain ⟨_,_⟩ := hm;obtain ⟨_,_⟩ := hk;omega)
  have hl : (m:ℝ) ≤ 6*k := by
    exact_mod_cast (show m ≤ 6*k by obtain ⟨_,_⟩ := hm;obtain ⟨_,_⟩ := hk;omega)
  have ht : Orbit.angle m k s ∈ Icc (Real.pi/3) (5*Real.pi/3) := by
    rw [Orbit.angle,mem_Icc,le_div_iff₀ hn,div_le_iff₀ hn]
    constructor
    · linarith only [hs.1,mul_le_mul_of_nonneg_left hl Real.pi_pos.le]
    linarith only [hs.2,mul_le_mul_of_nonneg_left hu Real.pi_pos.le]
  change Real.cos (Orbit.angle m k s) ≤ 1/2
  rw [← Real.cos_pi_div_three]
  by_cases h : Orbit.angle m k s ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h ht.1
  rw [← Real.cos_two_pi_sub (Orbit.angle m k s)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith only [h])
    (by linarith only [ht.2])

theorem separated (hc : ‖C‖ = 1) (hl : C.re ≤ 1/2) (hr : 0 ≤ r) :
    4/5 ≤ ‖(r:ℂ)-C‖ := by
  have he := BoundaryLog.norm_sq C 0
  rw [Complex.ofReal_zero,zero_sub,norm_neg,hc] at he
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [BoundaryLog.norm_sq]
  linarith only [he,sq_nonneg (r-1/2),mul_le_mul_of_nonneg_left hl hr]

theorem fraction (hc : ‖C‖ = 1) (hl : C.re ≤ 1/2) (hr : 0 ≤ r)
    (he : e ∈ Ioc (0:ℝ) (1/60)) (ht : ‖1-u‖ ≤ 3*e) :
    Small u C r ∧ ‖ratio u C r‖ ≤ (15/4)*e ∧ ‖ratio u C r‖ ≤ 1/16 := by
  have h : Small u C r := by
    apply BoundaryLog.supported hr (by norm_num : (0:ℝ)<4/5) (fun _ => separated hc hl)
    rw [norm_mul,hc,mul_one]
    linarith only [ht,he.2]
  have hh : ‖ratio u C r‖ ≤ (15/4)*e := by
    have hd := separated hc hl hr
    rw [ratio,norm_div,norm_mul,hc,mul_one,div_le_iff₀ (by linarith only [hd])]
    linarith only [ht,mul_le_mul_of_nonneg_left hd he.1.le]
  exact ⟨h,hh,by linarith only [hh,he.2]⟩

end
end VortexM2.Cotinus
