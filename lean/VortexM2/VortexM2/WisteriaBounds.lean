import VortexM2.WisteriaBox

open Filter Set
namespace VortexM2.Wisteria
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
open Cotinus (window)
open Maple (vector)
open Sorbus (time)
variable {C D Q W₀ T₀ : ℂ} {B₀ B₁ : ℕ → ℂ} {δ : ℝ}

theorem radius (ha : |V.re| ≤ 5/3) (hb : |V.im| ≤ 21/20)
    (hc : 2*V.re+V.im ≤ -247/100) : 1101/1000 ≤ ‖V‖ ∧ ‖V‖ ≤ 199/100 := by
  have he : ‖V‖^2 = V.re^2+V.im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq,sq]
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 247/100)
      (show 247/100 ≤ -(2*V.re+V.im) by linarith only [hc]) 2
    linarith only [he,hh,sq_nonneg (V.re-2*V.im)]
  apply le_of_sq_le_sq _ (by norm_num)
  have hu := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hv := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hu hv
  linarith only [he,hu,hv]

theorem vector_bounds (hp : Profile m F M) (hs : 0 < s) (ht : Sap.time s ∈ Ioc (1:ℝ) 9) :
    11/10 ≤ ‖vector m F s‖ ∧ ‖vector m F s‖ ≤ 2 := by
  have h₇ : knot 7 = 16 := by norm_num [knot]
  obtain ⟨i,hi,h⟩ := Aspen.locate (by decide : 1 ≤ 7)
    (show Sap.time s ∈ Icc (0:ℝ) (knot 7) from
      ⟨by linarith only [ht.1],by linarith only [ht.2,h₇]⟩)
  have hl : 3 ≤ i := by
    by_contra! hh
    have hn := h.2.trans (Sap.knot_mono.monotone (show i+1 ≤ 3 by omega))
    norm_num [knot] at hn
    exact not_lt.mpr hn ht.1
  have hd : i < 10 := by omega
  have hv := (Aspen.accurate hp hs (i:=i) (Or.inl ⟨hd,h⟩)).vector
  rw [Aspen.vectorAt,if_pos hd] at hv
  obtain ⟨ha,hb,hc⟩ := bounds hp.order ⟨hl,by omega⟩ h
  have hw := radius ha hb hc
  have he := abs_norm_sub_norm_le (vector m F s) (Petal.vector m i (Sap.time s))
  exact ⟨by linarith only [hw.1,(abs_le.mp (he.trans hv)).1],
    by linarith only [hw.2,(abs_le.mp (he.trans hv)).2]⟩

end
end VortexM2.Wisteria
