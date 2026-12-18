import VortexM2.MalusLow

open Filter Set
namespace VortexM2.Malus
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

open Myrica (site)
open Cotinus (window)
open Sequoia (cut starts walls inside ranges ends)
open Ligustrum (packet data)
open Laurel (band)


theorem branch_bound (hp : Profile m F M) (hd : window (site y)) (hy : y ∈ Icc (-1:ℝ) 1)
    (p : Bool) :
    ‖Ash.traceAt m 0 F (site y) start p (Oak.packet (packet m 0 y) 0 p)‖ ≤ 6/10^14 := by
  have hx : start ∈ Icc Clover.floor (ceiling (site y)) :=
    ⟨Lime.begins,Lime.before hd.full.phase⟩
  have hr : ‖Ash.response m 0 F (site y) start p‖ ≤ 630 := by
    rw [Ash.response,norm_div,Ash.direction_norm,div_one]
    exact (Lime.rate hp hd.full.phase hx 0 p).trans (Lime.budget_cap start)
  let w := Oak.packet (packet m 0 y) 0 p
  rw [Ash.traceAt,Ash.end_eq hp.order.1 hd.1 (by norm_num [Lime.start] : 0 < start)]
  change ‖Clover.direction m 0 (site y*start)^2*(Ash.weight m 0 F (site y) start p*w.p start*
    Ash.response m 0 F (site y) start p+w.q start)‖ ≤ _
  rw [norm_mul,norm_pow,Ash.direction_norm,one_pow,one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have hw := first hp hy p
  exact (add_le_add (mul_le_mul (mul_le_mul (weight hp hd hy p) hw.1 (norm_nonneg _)
    (by norm_num [Lime.start])) hr (norm_nonneg _) (by norm_num [Lime.start]))
    hw.2).trans (by norm_num [Lime.start])

theorem discard (hp : Profile m F M) (hd : window (site y)) (hy : y ∈ Icc (-1:ℝ) 1) :
    |Oak.value m F (packet m 0 y) (site y) start| ≤ 12/10^14 := by
  rw [Oak.value,Elm.value,Ash.branch]
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans
    ((add_le_add (branch_bound hp hd hy false) (branch_bound hp hd hy true)).trans (by norm_num)))

end
end VortexM2.Malus
