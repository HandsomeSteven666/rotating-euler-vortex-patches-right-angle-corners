import VortexM2.CatalpaTests
import VortexM2.CatalpaEdges

open Filter Set
namespace VortexM2.Catalpa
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

open Sequoia (walls starts cut ranges ends ordered factor)
open Laurel (band)
open Magnolia (packet)

theorem boundary (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (hj : j < 7) (hn : j ≠ 3) (p : Bool) :
    let x := cut (j+1)
    let u := Oak.packet (packet m j y) 0 p
    let v := Oak.packet (packet m (j+1) y) 0 p
    ‖u.p x-v.p x‖ ≤ 1/2^79 ∧ ‖u.q x-v.q x‖ ≤ 1/2^75 := by
  have he := aligned_all hp.order hj hn p
  rw [aligned,Bool.and_eq_true] at he
  obtain ⟨hx,ha,hx'⟩ := walls hj hn
  have hl : Flax.coord (band j) (Real.log (cut (j+1))) = 1 := by
    rw [hx,Real.log_exp,Flax.hi,Ginkgo.coordinate]
  have hr : Flax.coord (band (j+1)) (Real.log (cut (j+1))) = -1 := by
    rw [hx,Real.log_exp,ha,Flax.lo,Ginkgo.coordinate]
  have hpos : 0 < cut (j+1) := by rw [hx];exact Real.exp_pos _
  simp only [Oak.packet,Oak.retime,packet,Ginkgo.witness,Function.comp_apply,
    Laurel.scale,Laurel.point,Flax.step,Ginkgo.inverse,Real.exp_log hpos,if_neg (show j ≠ 7 by omega)]
  simp only [hl,hr]
  constructor
  · unfold factor at he
    by_cases h : j = 6
    · rw [if_pos h] at he
      rw [if_pos (show j+1 = 7 by omega),show cut (j+1) = Real.exp 2 by rw [h];rfl]
      exact changed (Magnolia.val_d hp.order (by omega : j < 8) p
        (show 1 ∈ Icc (-1:ℝ) 1 by norm_num) hy) he.1 hy
    rw [if_neg h] at he
    rw [if_neg (show j+1 ≠ 7 by omega)]
    exact (same he.1 hy).trans (by norm_num)
  have ht := (Cassis.shift_ok hp hy p).approx
  rw [Hazel.adjust,Hazel.adjust,← mul_sub,norm_mul,norm_mul,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hpos]
  exact (mul_le_mul (mul_le_mul hx' ht (norm_nonneg _) (by norm_num))
    (same he.2 hy) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem join_bound (hp : Profile m F M) (hd : Full d) (hx : x ∈ Icc start 8) (u v : Packet)
    (hh : ∀ p, ‖(Oak.packet u 0 p).p x-(Oak.packet v 0 p).p x‖ ≤ 1/2^79 ∧
      ‖(Oak.packet u 0 p).q x-(Oak.packet v 0 p).q x‖ ≤ 1/2^75) :
    |Oak.value m F u d x-Oak.value m F v d x| ≤ 1/2^50 := by
  have he (p : Bool) : Ash.cost m 0 F d x p (Oak.packet u 0 p) (Oak.packet v 0 p) ≤
      2592*(1/2^79) := by
    rw [Ash.cost,norm_mul]
    exact mul_le_mul ((weight_cap hp hd ⟨hx.1,hx.2.trans (by norm_num)⟩ p hx.2).trans
      (by norm_num : ((8:ℝ)*6+6)*(8*6) ≤ 2592)) (hh p).1 (norm_nonneg _) (by norm_num)
  have hm := seam hp hd (show x ∈ Icc start 96 from
    ⟨hx.1,hx.2.trans (by norm_num)⟩) he
  have ht : |Ash.term m 0 d x (Oak.packet u) (Oak.packet v)| ≤ 2*(1/2^75) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [Ash.flux,norm_mul,norm_pow,Ash.direction_norm,one_pow,one_mul,two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hh false).2 (hh true).2)
  unfold Oak.value
  rw [abs_le] at hm ht ⊢
  constructor <;> linarith only [hm.1,hm.2,ht.1,ht.2]

theorem join_at (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (hj : j < 7) (hn : j ≠ 3) :
    let d := Cassis.phase y
    let x := cut (j+1)
    |Oak.value m F (packet m j y) d x-Oak.value m F (packet m (j+1) y) d x| ≤ 1/2^50 :=
  join_bound hp (window hy).full ⟨starts (by omega : j+1 ≤ 8),(walls hj hn).2.2⟩ _ _
    (boundary hp hy hj hn)

end
end VortexM2.Catalpa
