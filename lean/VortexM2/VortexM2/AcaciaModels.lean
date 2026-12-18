import VortexM2.AcaciaHeight

open Filter Set
namespace VortexM2.Acacia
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
open Sorbus (site window)

theorem radius (v : Pair) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖v.val y‖ ≤ (weight v:ℝ)/2^102+17/12 := by
  have hh : ‖Aspen.linear 1‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    norm_num [Aspen.linear]
  have ht : ‖Aspen.linear 1‖ ≤ 17/12 := by nlinarith only [hh]
  exact (Willow.norm_le_norm_sub_add _ _).trans ((add_le_add (norm_delta v hy) ht))

theorem low_bound (hm : m ∈ Icc 2 3) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖low m y-Aspen.linear 1‖ ≤ 17/100 := by
  have hc := light_all hm
  simp only [light,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hh : 100*(weight (half m):ℝ) ≤ 17*2^102 := by exact_mod_cast hc.1.1.1.1.2
  exact (norm_delta _ hy).trans (by linarith only [hh])

theorem size (hm : m ∈ Icc 2 3) (hy : y ∈ Icc (-1:ℝ) 1) :
    1 ≤ ‖high m y‖ ∧ ‖high m y‖ ≤ 39/20 := by
  have hc := light_all hm
  simp only [light,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hh : (weight (top m):ℝ) ≤ 2^101 := by exact_mod_cast hc.1.1.1.2
  have hb : (Density.mass (tilt (top m).r):ℝ) ≤ 2^100 := by exact_mod_cast hc.1.1.2
  refine ⟨le_trans ?_ (Complex.abs_re_le_norm _),(radius _ hy).trans (by linarith only [hh])⟩
  have he : (terms 0 (tilt (top m).r)).eval y = (terms 0 (row (top m).r)).eval y+5*2^100 := by
    unfold tilt
    cases row (top m).r <;> simp [Wall.add,terms,Polynomial.Chebyshev.T_zero] <;> ring
  have h := Hemlock.sum_bound hy (tilt (top m).r) 0
  rw [he,abs_le] at h
  change 1 ≤ |atY (top m).r y|
  exact le_trans (by rw [atY,Calyx.value];linarith only [h.2,hb]) (neg_le_abs _)

theorem turn_bound (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    ‖shift m F (site y) p‖ ≤ 33/20 := by
  have hc := light_all hp.order
  simp only [light,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hh : 100*(weight (here m):ℝ) ≤ 19*2^102 := by exact_mod_cast hc.1.1.1.1.1
  rw [shift,norm_neg,Maple.pick_norm]
  exact (Willow.norm_le_norm_sub_add _ _).trans
    ((add_le_add (mid_ok hp hy) (radius _ hy)).trans (by linarith only [hh]))

theorem low_norm (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖Maple.vector m F (site y*(1/2))‖ ≤ 8/5 := by
  have hc := light_all hp.order
  simp only [light,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hh : 100*(weight (half m):ℝ) ≤ 17*2^102 := by exact_mod_cast hc.1.1.1.1.2
  exact (Willow.norm_le_norm_sub_add _ _).trans
    ((add_le_add (half_ok hp hy) (radius _ hy)).trans (by linarith only [hh]))

theorem direction (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Close (shift m F (site y) p) (turn m p y) 2 (1/2^74) := by
  refine Willow.close (turn_bound hp hy p) ?_ (by norm_num)
  rw [shift,turn,← neg_sub',norm_neg,Maple.pick_sub,Maple.pick_norm]
  exact mid_ok hp hy

theorem constant (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    Close (Tamarix.turn m p y) (turn m p y) 3 (1/2^73) := by
  have ht := direction hp hy p
  have hh := (Tamarix.shift_ok hp hy p).gap
  rw [norm_sub_rev] at hh
  refine Willow.close ((Willow.norm_le_norm_sub_add _ _).trans (add_le_add hh ht.exact)) ?_
    (by norm_num)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hh ht.gap).trans (by norm_num))

theorem small (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Close (Maple.vector m F (site y*(1/2))) (low m y) 2 (1/2^74) :=
  Willow.close (low_norm hp hy) (half_ok hp hy) (by norm_num)

theorem large (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    Close (Maple.vector m F (site y*96)) (high m y) 2 (1/2^74) := by
  refine ⟨(Willow.norm_le_norm_sub_add _ (high m y)).trans ?_,(size hp.order hy).2.trans (by norm_num),
    top_ok hp hy⟩
  exact (add_le_add (top_ok hp hy) (size hp.order hy).2).trans (by norm_num)

end
end VortexM2.Acacia
