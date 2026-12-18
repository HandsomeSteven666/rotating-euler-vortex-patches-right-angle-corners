import VortexM2.MyricaFit

open Filter Set
namespace VortexM2.Myrica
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

open Willow (Close same)
open Laurel (State state)
variable {w q : State} {α β γ δ ε η μ : ℝ} {O O₀ E S V₀ T₀ X₀ Y₀ D H J K N P : ℂ}


def ideal (m : ℕ) (t : ℝ) : State :=
  let q := data m
  ⟨atTime q.e t,q.v.eval (loc t),q.u.eval (loc t),q.g.eval (loc t),0,0,0⟩

open Salix (chain valid mul_bound first_ok last_ok vector_ok plus_ok)

structure ModelFit (q w : State) : Prop where
  e : Close q.e w.e (1/4) (1/2^84)
  v : Close q.v w.v (9/4) (1/2^76)
  u : Close q.u w.u (3/5) (1/2^77)
  g : Close q.g w.g (15/2) (1/2^74)

theorem phase (ht : t ∈ Icc (5/2:ℝ) 9) : Grove.angle t ∈ Ioc (0:ℝ) (9/20) := by
  have he : (27/10:ℝ)^2 ≤ Real.exp t := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (show (2:ℝ) ≤ t by linarith only [ht.1]))
    rw [show (2:ℝ) = (2:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) _
  refine ⟨by unfold Grove.angle;positivity,?_⟩
  rw [Grove.angle,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [he,Real.pi_lt_d2]

theorem full (ht : t ∈ Icc (5/2:ℝ) 9) : t ∈ Icc (5/2:ℝ) 9 := ⟨ht.1,by linarith only [ht.2]⟩

theorem slope (hp : Profile m F M) (ht : t ∈ Icc (5/2:ℝ) 9) :
    Close (Holly.slope m t) ((atTime (data m).s t:ℂ)+I) (9/2) (1/2^78) := by
  refine Willow.close (α:=4) ?_ ?_ (by norm_num)
  · refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I]
    exact (add_le_add (Willow.norm_slope m ⟨(phase ht).1,(phase ht).2.trans (by linarith only [Real.pi_gt_three])⟩) le_rfl).trans (by norm_num)
  rw [Holly.slope,add_sub_add_right_eq_sub,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_sub_comm]
  exact (fit hp (full ht)).slope

theorem control (hp : Profile m F M) (ht : t ∈ Icc (5/2:ℝ) 9) :
    ModelFit (Laurel.oracle m F t) (ideal m t) := by
  have hs := phase ht
  have hv := verified hp.order
  rw [valid,Bool.and_eq_true] at hv
  have he := fit hp (full ht)
  have hm : 2 ≤ (m:ℝ) := by exact_mod_cast hp.order.1
  have hn : 0 < (m:ℝ) := by linarith only [hm]
  have e : Close (↑(Holly.angle m t)) (↑(atTime (data m).e t)) (1/4) (1/2^84) := by
    refine Willow.close (α:=9/40) ?_ ?_ (by norm_num)
    · rw [Complex.norm_real,Real.norm_eq_abs,Holly.angle,abs_of_pos (div_pos hs.1 hn),
        div_le_iff₀ hn]
      linarith only [hm,hs.2]
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact he.angle
  have hl : Sap.time (Grove.angle t) ∈ Ioc (1:ℝ) 9 := by
    rw [Sap.time,Grove.angle,Real.log_mul Real.pi_pos.ne' (Real.exp_pos _).ne',Real.log_exp]
    constructor <;> linarith only [ht.1,ht.2]
  have v : Close (Maple.vector m F (Grove.angle t)) ((data m).v.eval (loc t)) (9/4) (1/2^76) :=
    Willow.close (Wisteria.vector_bounds hp hs.1 hl).2 he.motion (by norm_num)
  have hu := mul_bound (first_ok _) (vector_ok _) (vector_ok _) hv.1 (inside (full ht))
  have u := chain (e.mul v) hu (μ:=1/2^77) (β:=3/5) (by norm_num) (by norm_num)
  have hg := mul_bound (plus_ok _) (last_ok _) (vector_ok _) hv.2 (inside (full ht))
  have h₁ := same (norm_one (α:=ℂ)).le
  exact ⟨e,v,u,chain ((h₁.add u).mul (slope hp ht)) hg (by norm_num) (by norm_num)⟩

end
end VortexM2.Myrica
