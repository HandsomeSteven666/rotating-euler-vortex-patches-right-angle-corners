import VortexM2.LaurelError

open Filter Set
namespace VortexM2.Laurel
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
variable {O O₀ E S V₀ T₀ X₀ Y₀ D H J K : ℂ} {α β γ δ ε η ρ : ℝ}
variable {q w : State} {r₀ : Region}
def oracle (m : ℕ) (F : ℝ → ℝ) (t : ℝ) : State :=
  state (Holly.angle m t) (Maple.vector m F (Grove.angle t)) (Holly.slope m t)

def ideal (m : ℕ) (t : ℝ) : State :=
  let q := Holly.data m
  ⟨q.e.val t,(q.v m).val t,q.u.val t,q.g.val t,q.sq.val t,q.vg.val t,q.vu.val t⟩

structure Near (w w₀ : State) : Prop where
  e : ‖w.e-w₀.e‖ ≤ 1/2^78
  v : ‖w.v-w₀.v‖ ≤ 1/2^78
  u : ‖w.u-w₀.u‖ ≤ 1/2^78
  g : ‖w.g-w₀.g‖ ≤ 1/2^78
  sq : ‖w.sq-w₀.sq‖ ≤ 1/2^78
  vg : ‖w.vg-w₀.vg‖ ≤ 1/2^78
  vu : ‖w.vu-w₀.vu‖ ≤ 1/2^78

theorem connect (ha : ‖Z‖ ≤ α) (he : ‖Z-W‖ ≤ ε) (hh : ‖W-X‖ ≤ 1/2^78)
    (hu : ε+1/2^78 ≤ η) (hv : α+η ≤ γ) : Close Z X γ η :=
  Willow.close ha ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add he hh).trans hu)) hv

theorem real_bounds (hp : Profile m F M) (ht : t ∈ Icc (32:ℝ) 128) :
    Holly.Norms (Holly.angle m t) (Maple.vector m F (Grove.angle t)) (Holly.slope m t)
      (Holly.data m) (Holly.reduced t) ∧
    ‖(↑(Holly.angle m t):ℂ)‖ ≤ 1/2^43 := by
  have hc := Holly.verified hp.order
  simp only [Holly.valid,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h₀,hr⟩,hl⟩,_⟩ := hc
  have hv := hl
  simp only [Holly.limit,Bool.and_eq_true] at hv
  have v := Holly.vector_ok hp ht h₀ hv.1.1.1.1.1
  have e := Holly.angle_ok hp ht h₀
  have g := Holly.slope_ok hp ht h₀
  exact ⟨Holly.norms v e g hr hl (Holly.inside ht),e.exact⟩

theorem bound (hp : Profile m F M) (ht : t ∈ Icc (32:ℝ) 128)
    (hc : Near (ideal m t) w) : Bound (oracle m F t) w := by
  have h := Holly.control hp ht
  obtain ⟨hn,he⟩ := real_bounds hp ht
  exact ⟨connect he h.e hc.e (by norm_num) (by norm_num),
    connect h.size h.v hc.v (by norm_num) (by norm_num),
    connect hn.u.exact h.u hc.u (by norm_num) (by norm_num),
    connect hn.g.exact h.g hc.g (by norm_num) (by norm_num),
    connect hn.sq.exact h.sq hc.sq (by norm_num) (by norm_num),
    connect hn.vg.exact h.vg hc.vg (by norm_num) (by norm_num),
    connect hn.vu.exact h.vu hc.vu (by norm_num) (by norm_num)⟩

end
end VortexM2.Laurel
