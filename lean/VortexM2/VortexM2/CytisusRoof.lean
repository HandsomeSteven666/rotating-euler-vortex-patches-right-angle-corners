import VortexM2.CytisusScaling

open Filter Set
namespace VortexM2.Cytisus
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
open Aster (topX upper)
open Willow (Close)

def longTurn (m : ℕ) (p : Bool) (y : ℝ) := -Maple.pick p ((wide m).val y)

theorem mult {v w : Acacia.Pair} (hc : validPair v w = true) (hy : y ∈ Icc (-1:ℝ) 1)
    (hh : Close Z (v.val y) 3 (1/2^73)) :
    Close ((topX:ℂ)*Z) (w.val y) 25 (1/2^69) := by
  have ht : ‖(topX:ℂ)‖ ≤ 8 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Aster.top_pos]
    exact Aster.top_cap
  have ha := (Willow.same ht).mul hh
  refine Willow.close ha.exact ?_ (by norm_num)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add ha.gap (approx_pair hc hy hh.approx)).trans (by norm_num))

theorem high (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Close (upper m F y) ((roof m).val y) 25 (1/2^69) := by
  rw [Aster.upper_eq]
  have hh := Aster.large hp hy
  exact mult (fitted hp.order).2 hy ⟨hh.exact,hh.approx,hh.gap.trans (by norm_num)⟩

theorem long (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Close ((topX:ℂ)*Myrica.turn m p y) (longTurn m p y) 25 (1/2^69) := by
  have hh := Aster.constant hp hy p
  have ha := approx_pair (fitted hp.order).1 hy ((Aster.size hp.order hy).1.trans (by norm_num))
  have ht : ‖(topX:ℂ)‖ ≤ 8 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Aster.top_pos]
    exact Aster.top_cap
  have hb := (Willow.same ht).mul hh
  refine Willow.close hb.exact ?_ (by norm_num)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((topX:ℂ)*Aster.turn m p y) _).trans ?_
  have he : (topX:ℂ)*Aster.turn m p y =
      -Maple.pick p ((topX:ℂ)*(Aster.here m).val y) := by
    cases p <;> simp only [Maple.pick,Aster.turn,if_true,Bool.false_eq_true,if_false,map_mul,
      Complex.conj_ofReal,mul_neg]
  refine (add_le_add hb.gap (le_of_eq_of_le ?_ ha)).trans (by norm_num)
  rw [he,longTurn,← neg_sub',norm_neg,Maple.pick_sub,Maple.pick_norm]

theorem endRatio (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1)
    (hd : Cotinus.window (site y)) (p : Bool) :
    Yew.Ratio (shift m F (site y) p/upper m F y) ((roof m).val y) (Aster.turn m p y) := by
  have hc := Aster.floor hp hy hd
  have hn : upper m F y ≠ 0 := norm_pos_iff.mp (by linarith only [hc])
  have hh := Aster.direction hp hy p
  have hb := (high hp hy).gap
  have hs := Aster.ratio_bound hp hy hd p
  refine ⟨hs.trans (by norm_num),?_,?_⟩
  · linarith only [hc,hb,Willow.norm_le_norm_sub_add (upper m F y) ((roof m).val y)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (shift m F (site y) p) _).trans ?_
  have he (Z : ℂ) : (roof m).val y*(Z/upper m F y)-Z =
      ((roof m).val y-upper m F y)*(Z/upper m F y) := by
    rw [sub_mul,mul_div_cancel₀ _ hn]
  rw [he,norm_mul,norm_sub_rev]
  exact (add_le_add (mul_le_mul hb hs (norm_nonneg _) (by norm_num)) hh.gap).trans
    (by norm_num)

end
end VortexM2.Cytisus
