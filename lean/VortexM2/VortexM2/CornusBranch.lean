import VortexM2.CornusEdges

open Filter Set
namespace VortexM2.Cornus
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
open Aster (topX)
open Ligustrum (packet)
open Cotinus (window)
theorem above (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hd : window (site y))
    (p : Bool) :
    ‖Ash.traceAt m 0 F (site y) topX p (Oak.packet (packet m 6 y) 0 p)-finalHi m p y‖ ≤
      2/10^14 := by
  obtain ⟨_,_,_,_,hd₁,hh⟩ := values hp.order p hy
  rw [Ash.traceAt,Ash.end_eq hp.order.1 hd.1 Aster.top_pos]
  have he : Flax.coord (Laurel.band 6) 2 = 1 := by norm_num [Flax.coord,Laurel.band]
  simp only [Oak.packet,Oak.retime,Function.comp_apply,packet,Ginkgo.witness,
    Laurel.scale,if_neg (show 6 ≠ (7:ℕ) by decide),topX,Real.log_exp,he]
  rw [upper_eq hp hy hd]
  exact upper_error (Cytisus.high hp hy) (Aster.direction hp hy p) hd₁
    (Cytisus.top_log hp hy hd p) (Cytisus.long hp hy p) hh hp hy

theorem below (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hd : window (site y))
    (p : Bool) :
    ‖Ash.traceAt m 0 F (site y) (1/2) p (Oak.packet (packet m 3 y) 0 p)-
      Ash.traceAt m 0 F (site y) (1/2) p (Oak.packet (packet m 4 y) 0 p)-
      finalLo m p y/8‖ ≤ 1/10^14 := by
  obtain ⟨hd₁,hh,hb,hk,_,_⟩ := values hp.order p hy
  rw [Ash.traceAt,Ash.traceAt,Ash.end_eq hp.order.1 hd.1 (by norm_num : (0:ℝ) < 1/2),
    Ash.end_eq hp.order.1 hd.1 (by norm_num : (0:ℝ) < 1/2),Ash.jump_eq]
  simp only [Oak.packet,Oak.retime,Function.comp_apply,packet,Ginkgo.witness,
    Laurel.scale,if_neg (show 3 ≠ (7:ℕ) by decide),if_neg (show 4 ≠ (7:ℕ) by decide)]
  rw [lower_eq hp hy hd]
  exact lower_error (Aster.small hp hy) (Aster.direction hp hy p) hd₁ hb
    (Cytisus.side_log hp hy p) (Aster.constant hp hy p) hh hk hp hy

theorem result (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hd : window (site y)) :
    |Malus.upper m F y+Malus.jump m F y-output m y| ≤ 6/10^14 := by
  have ht := Elm.split_pair (above hp hy hd false) (above hp hy hd true)
  have hl : |Malus.jump m F y-(finalLo m false y/8+finalLo m true y/8).re| ≤
      2*(1/10^14) := by
    rw [Malus.jump,Oak.value,Oak.value,Elm.value,Elm.value,Ash.branch,Ash.branch,
      ← Complex.sub_re,add_sub_add_comm]
    exact Elm.split_pair (below hp hy hd false) (below hp hy hd true)
  rw [output,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add ht hl).trans (by norm_num))

theorem projected (hp : Profile m F M) (hi : i ∈ Icc 3 5) (hy : y ∈ Icc (-1:ℝ) 1) :
    |Malus.near m F i y-output m (Myrica.axis i y)| ≤ 6/10^14 :=
  result hp (Myrica.fits_axis hi hy) (by rw [Myrica.at_axis]; exact Cotinus.later hi.1 hy)

end
end VortexM2.Cornus
