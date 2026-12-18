import VortexM2.ElmTaylor

open Filter Set
namespace VortexM2.Elm
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Ash (major shift)

theorem weight_bound (hp : Profile m F M) (hd : d ∈ Ioc 0 Real.pi) (p : Bool) :
    ‖Ash.weight m 0 F d start p‖ ≤ 12*start := by
  have hh := Clover.floor_pos.trans_le Lime.begins
  have hv := Clover.within hd (show start ∈ Icc Clover.floor (ceiling d) from
    ⟨Lime.begins,Lime.before hd⟩)
  have hm : 2 ≤ (m:ℝ) := by exact_mod_cast hp.order.1
  have hn : 0 < (m:ℝ) := by linarith only [hm]
  have ht : ‖shift m F d p‖ ≤ 3 := by
    have he := Lime.near hp hd p
    have hw : ‖Maple.gap m 0 F d start p‖ ≤ 3 := by
      rw [Maple.gap,Maple.step,norm_mul,Ash.direction_norm,mul_one,norm_div,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos (div_pos hd.1 hn),div_le_iff₀ (div_pos hd.1 hn)]
      exact he
    rwa [Ash.gap_eq,norm_mul,Ash.direction_norm,one_mul] at hw
  have hb : ‖major m 0 F d start‖ ≤ start*3 := by
    rw [major,Ash.foot,if_pos rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
    apply mul_le_mul_of_nonneg_left _ hh.le
    rw [Maple.vector,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hv.1 hn),
      div_le_iff₀ (div_pos hv.1 hn),norm_sub_rev]
    exact Lime.near hp hv true
  have ha : ‖major m 0 F d start+shift m F d p‖ ≤ 4 := by
    refine (norm_add_le _ _).trans ((add_le_add hb ht).trans ?_)
    norm_num [start]
  rw [Ash.weight,Maple.scale,if_pos rfl,Complex.ofReal_one,one_mul,norm_mul]
  exact (mul_le_mul ha hb (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem low_weight (hp : Profile m F M) (hd : d ∈ Ioc 0 Real.pi) (p : Bool) (D C : ℂ)
    (hD : ‖Ash.weight m 0 F d start p*D‖ ≤ 12*start) :
    ‖Ash.endValue m 0 F d start p D C-Ash.flux m 0 d start C‖ ≤ 11/10^14 := by
  have hx : start ∈ Icc Clover.floor (ceiling d) := ⟨Lime.begins,Lime.before hd⟩
  have hr : ‖Ash.response m 0 F d start p‖ ≤ 630 := by
    rw [Ash.response,norm_div,Ash.direction_norm,div_one]
    exact (Lime.rate hp hd hx 0 p).trans (Lime.budget_cap start)
  change ‖Clover.direction m 0 (d*start)^2*(Ash.weight m 0 F d start p*D*
    Ash.response m 0 F d start p+C)-_‖ ≤ _
  rw [Ash.flux,← mul_sub,add_sub_cancel_right,norm_mul,norm_pow,Ash.direction_norm,
    one_pow,one_mul,norm_mul]
  exact (mul_le_mul hD hr (norm_nonneg _) (by norm_num [start])).trans (by norm_num [start])

theorem lower (hp : Profile m F M) (hd : d ∈ Ioc 0 Real.pi) (p : Bool) (D C : ℂ)
    (hD : ‖D‖ ≤ 1) :
    ‖Ash.endValue m 0 F d start p D C-Ash.flux m 0 d start C‖ ≤ 11/10^14 := by
  apply low_weight hp hd
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hD).trans (weight_bound hp hd p)

end
end VortexM2.Elm
