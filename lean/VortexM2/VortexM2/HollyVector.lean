import VortexM2.HollyPhase

open Filter Set
namespace VortexM2.Holly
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

open Willow (Close)
variable {q : Factors}
def slope (m : ℕ) (t : ℝ) : ℂ := (Maple.slope (Sepal.source m) (Grove.angle t):ℂ)+I

theorem vector_ok (hp : Profile m F M) (ht : t ∈ Icc (32:ℝ) 128) (hc : initial m q = true)
    (hs : (q.v m).size 3 = true) :
    Close (Maple.vector m F (Grove.angle t)) ((q.v m).eval (reduced t)) 4 (1/2^75) := by
  simp only [initial,Bool.and_eq_true] at hc
  have he := (fit hp ht).motion
  have hr := drift (v₀:=q.v m) hc.1.2 ht
  simp only [Field.val,Factors.v,Word.val] at hr
  unfold vector at he
  have hv := size_ok hs (inside ht)
  have hd := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he hr)
  exact ⟨(Willow.norm_le_norm_sub_add _ _).trans ((add_le_add hd hv).trans (by norm_num)),
    hv.trans (by norm_num),hd.trans (by norm_num)⟩

theorem slope_ok (hp : Profile m F M) (ht : t ∈ Icc (32:ℝ) 128) (hc : initial m q = true) :
    Close (slope m t) (((raw q m).eval (reduced t):ℂ)+I) 5 (1/2^77) := by
  simp only [initial,Bool.and_eq_true] at hc
  have hg := (fit hp ht).slope
  rw [abs_sub_comm] at hg
  have ha := small ht
  refine Willow.close (α:=4) ?_ ?_ (by norm_num)
  · refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I]
    exact (add_le_add (Willow.norm_slope m (show Grove.angle t ∈ Ioc 0 Real.pi from
      ⟨ha.1,ha.2.trans (by linarith only [Real.pi_gt_three])⟩)) le_rfl).trans (by norm_num)
  rw [slope,add_sub_add_right_eq_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (abs_sub_le _ _ _).trans ((add_le_add hg (word_ok hc.2 ht)).trans (by norm_num))

end
end VortexM2.Holly
