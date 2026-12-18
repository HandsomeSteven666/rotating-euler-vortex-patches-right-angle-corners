import VortexM2.AraliaEdges

open Filter Set
namespace VortexM2.Aralia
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

open Ilex (form)
open Willow (Close)
variable {A₁ A₂ V₁ V₂ D₁ D₂ L₁ L₂ T₁ T₂ H₁ H₂ S₁ S₂ : ℂ}

theorem upper_error (hv : Close V₁ V₂ 2 (1/2^74)) (hs : Close S₁ S₂ 2 (1/2^74))
    (hd : Close D₁ D₂ 5 (1/2^83)) (hl : Close L₁ L₂ 2 (1/2^65))
    (ht : Close T₁ T₂ 3 (1/2^73)) (hh : Close H₁ H₂ 7 (1/2^83))
    (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖Ash.flux m 0 (Sorbus.site y) 96
      (form (96*V₁+S₁) V₁ D₁ L₁ (96*T₁) H₁)-
      factor m true y*form (96*V₂+S₂) V₂ D₂ L₂ (96*T₂) H₂‖ ≤ 2/10^14 := by
  have hc := Willow.same (show ‖(96:ℂ)‖ ≤ 96 by norm_num)
  have ha := (hc.mul hv).add hs
  exact flux hp hy (p:=true) (by norm_num [freq])
    (((((ha.mul ha).mul hv).mul hd).mul hl).sub ((hc.mul ht).mul hh)) (by norm_num)

theorem lower_error {K₁ K₂ B₁ B₂ : ℂ}
    (hv : Close V₁ V₂ 2 (1/2^74)) (hs : Close S₁ S₂ 2 (1/2^74))
    (hd : Close D₁ D₂ 5 (1/2^83)) (hb : Close B₁ B₂ 5 (1/2^83))
    (hl : Close L₁ L₂ 12 (1/2^63))
    (ht : Close T₁ T₂ 3 (1/2^73)) (hh : Close H₁ H₂ 7 (1/2^83))
    (hk : Close K₁ K₂ 7 (1/2^83))
    (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖Ash.flux m 0 (Sorbus.site y) (1/2)
      (form (V₁+2*S₁) V₁ (D₁-B₁) L₁ (4*T₁) (H₁-K₁)/8)-
      factor m false y*form (V₂+2*S₂) V₂ (D₂-B₂) L₂ (4*T₂) (H₂-K₂)/8‖ ≤ 1/10^14 := by
  have hc := Willow.same (show ‖(2:ℂ)‖ ≤ 2 by norm_num)
  have hf := Willow.same (show ‖(4:ℂ)‖ ≤ 4 by norm_num)
  have hg := Willow.same (show ‖(8:ℂ)⁻¹‖ ≤ 1/8 by norm_num)
  have ha := hv.add (hc.mul hs)
  have hm₁ := (((ha.mul ha).mul hv).mul (hd.sub hb)).mul hl
  have hm₂ := (hf.mul ht).mul (hh.sub hk)
  rw [mul_div_assoc,div_eq_mul_inv _ (8:ℂ),div_eq_mul_inv _ (8:ℂ)]
  exact flux hp hy (p:=false) (by norm_num [freq]) ((hm₁.sub hm₂).mul hg) (by norm_num)

end
end VortexM2.Aralia
