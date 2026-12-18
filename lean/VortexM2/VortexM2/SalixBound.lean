import VortexM2.SalixSize

open Filter Set
namespace VortexM2.Salix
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
  ⟨atTime q.e t,q.v.val t,q.u.val t,q.g.val t,0,0,0⟩

structure ModelFit (q w : State) : Prop where
  e : Close q.e w.e (1/32) (1/2^84)
  v : Close q.v w.v 2 (1/2^76)
  u : Close q.u w.u (1/12) (1/2^80)
  g : Close q.g w.g 5 (1/2^75)

theorem chain (h : Close Z W α ε) (hc : ‖W-X‖ ≤ η)
    (hu : ε+η ≤ μ) (hb : α+μ ≤ β) : Close Z X β μ :=
  Willow.close h.exact ((norm_sub_le_norm_sub_add_norm_sub _ W _).trans
    ((add_le_add h.gap hc).trans hu)) hb

theorem slope (hp : Profile m F M) (ht : t ∈ Icc (4:ℝ) 20) :
    Close (Holly.slope m t) ((atTime (data m).s t:ℂ)+I) (9/2) (1/2^78) := by
  refine Willow.close (α:=4) ?_ ?_ (by norm_num)
  · refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,Complex.norm_I]
    exact (add_le_add (Willow.norm_slope m ⟨(phase ht).1,(phase ht).2.trans (by linarith only [Real.pi_gt_three])⟩) le_rfl).trans (by norm_num)
  rw [Holly.slope,add_sub_add_right_eq_sub,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_sub_comm]
  exact (fit hp ht).slope

theorem control (hp : Profile m F M) (ht : t ∈ Icc (4:ℝ) 20) :
    ModelFit (Laurel.oracle m F t) (ideal m t) := by
  have hs := phase ht
  have hv := verified hp.order
  rw [valid,Bool.and_eq_true] at hv
  have he := fit hp ht
  have hm : 2 ≤ (m:ℝ) := by exact_mod_cast hp.order.1
  have hn : 0 < (m:ℝ) := by linarith only [hm]
  have e : Close (↑(Holly.angle m t)) (↑(atTime (data m).e t)) (1/32) (1/2^84) := by
    refine Willow.close (α:=3/100) ?_ ?_ (by norm_num)
    · rw [Complex.norm_real,Real.norm_eq_abs,Holly.angle,abs_of_pos (div_pos hs.1 hn),
        div_le_iff₀ hn]
      linarith only [hm,hs.2]
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact he.angle
  have v : Close (Maple.vector m F (Grove.angle t)) ((data m).v.val t) 2 (1/2^76) :=
    ⟨(Willow.norm_le_norm_sub_add _ _).trans
       ((add_le_add he.motion (bound hp.order ht)).trans (by norm_num)),
       (bound hp.order ht).trans (by norm_num),he.motion⟩
  have hu := mul_bound (first_ok _) (vector_ok _) (vector_ok _) hv.1 (inside ht)
  have u := chain (e.mul v) hu (μ:=1/2^80) (β:=1/12) (by norm_num) (by norm_num)
  have hg := mul_bound (plus_ok _) (last_ok _) (vector_ok _) hv.2 (inside ht)
  have h₁ := same (norm_one (α:=ℂ)).le
  exact ⟨e,v,u,chain ((h₁.add u).mul (slope hp ht)) hg (by norm_num) (by norm_num)⟩

end
end VortexM2.Salix
