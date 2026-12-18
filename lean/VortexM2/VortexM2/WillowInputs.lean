import VortexM2.WillowTrace

open Filter Set
namespace VortexM2.Willow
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

theorem small (hy : y ∈ Icc (-1:ℝ) 1) : phase y ∈ Ioc 0 (1/2^105) := by
  have hp : (2718/1000:ℝ)^77 ≤ Real.exp 77 := by
    rw [show (77:ℝ) = (77:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
  have ht : 77 ≤ Alder.outer y := by unfold Alder.outer;linarith only [hy.1]
  unfold phase Limit.angle
  refine ⟨by positivity,?_⟩
  rw [show 1-(1+Alder.outer y) = -Alder.outer y by ring,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  linarith only [Real.pi_lt_four,hp.trans (Real.exp_le_exp.mpr ht)]

theorem step_mem (hx : x ∈ Icc (-1:ℝ) 1) : step x ∈ Ioc 0 (11/4) := by
  refine ⟨Real.exp_pos _,(Real.exp_le_exp.mpr (show Alder.inner x ≤ 1 from ?_)).trans ?_⟩
  · unfold Alder.inner
    linarith only [hx.2]
  · linarith only [Real.exp_one_lt_d9]

theorem angle_close (hm : m ∈ Icc 2 3) (hy : y ∈ Icc (-1:ℝ) 1) :
    Close (↑(phase y/m:ℝ)) 0 (1/2^105) (1/2^105) := by
  have hh := small hy
  have hn : 2 ≤ (m:ℝ) := by exact_mod_cast hm.1
  have ht : ‖(↑(phase y/m:ℝ):ℂ)‖ ≤ 1/2^105 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos
      (div_pos hh.1 (by linarith only [hn])),div_le_iff₀ (by linarith only [hn])]
    linarith only [hh.2,hn]
  exact ⟨ht,by norm_num,by rwa [sub_zero]⟩

theorem norm_vector (hp : Profile m F M) (hs : late s) : ‖Maple.vector m F s‖ ≤ 5/2 := by
  have hb : ‖Aspen.linear 1‖ ≤ 2 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    norm_num [Aspen.linear]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add (Fir.vector hp hs) hb).trans (by norm_num))

theorem norm_slope (m : ℕ) (hs : s ∈ Ioc 0 Real.pi) :
    |Maple.slope (Sepal.source m) s| ≤ 3 := by
  have hh := Birch.size_kernel (Birch.valid m) (Bridge.zmem hs)
  rw [Bud.raw_source] at hh
  have hl := (div_le_one Real.pi_pos).mpr hs.2
  rw [Birch.slope_eq,abs_mul,abs_of_nonneg (sub_nonneg.mpr hl)]
  exact (mul_le_mul (sub_le_self 1 (div_nonneg hs.1.le Real.pi_pos.le)) hh
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

def factor (m : ℕ) (x y : ℝ) : ℂ := ((Alder.g m).atPoint x y:ℂ)+I

structure Inputs (e x : ℝ) (V T G X V₀ T₀ G₀ : ℂ) : Prop where
  angle : Close e 0 (1/2^105) (1/2^105)
  step : Close x X 3 (1/2^102)
  vector : Close V V₀ 3 (1/2^76)
  offset : Close T T₀ 3 (1/2^76)
  slope : Close G G₀ 5 (1/2^78)

theorem inputs (hp : Profile m F M) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1)
    (p : Bool) :
    Inputs (phase y/m) (step x) (Maple.vector m F (Alder.site x y))
      (shift m F (phase y) p) ((Maple.slope (Sepal.source m) (Alder.site x y):ℂ)+I)
      (Stem.poly digits x) (Alder.vector m x y) (shiftAt m p y) (factor m x y) := by
  have hd := small hy
  have hx' := step_mem hx
  have hs : late (Alder.site x y) :=
    ⟨mul_pos hd.1 hx'.1,(mul_le_mul hd.2 hx'.2 hx'.1.le (by norm_num)).trans (by norm_num)⟩
  refine ⟨angle_close hp.order hy,?_,close (norm_vector hp hs)
    (Alder.vector_error hp.near hx hy) (by norm_num),?_,?_⟩
  · refine close (α:=11/4) ?_ ?_ (by norm_num)
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx'.1]
      exact hx'.2
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact growth checked hx
  · refine close (α:=5/2) ?_ (shift_close hp hy p) (by norm_num)
    rw [shift,norm_neg,Maple.pick_norm]
    exact norm_vector hp ⟨hd.1,hd.2.trans (by norm_num)⟩
  refine close (α:=4) ?_ ?_ (by norm_num)
  · refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I]
    linarith only [norm_slope m hs.phase]
  rw [factor,add_sub_add_right_eq_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_sub_comm]
  exact Alder.slope_error hp.order hx hy

end
end VortexM2.Willow
