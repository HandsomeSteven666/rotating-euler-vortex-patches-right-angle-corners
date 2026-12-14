import VortexM2.Center34Newton

/-! Explicit remaining estimates for m = 3, 4. All operators, the flux and
angular velocity are functions of the two rational coefficient arrays. -/
open Set
namespace VortexM2.Low
open Sector FiniteCert
noncomputable section

def Certified (m : ℕ) (c : List ℚ) (x : E) :=
  x ∈ region ∧ (∀ d ∈ Ioc 0 Real.pi, H m (graph c x) d (graph c x d) = 0) ∧
    CertifiedMfoldRightAnglePatch m (graph c x) (speed m (graph c x))

theorem cert {m : ℕ} {c : List ℚ} {a S Z Y C Γ q slack : ℝ}
    (hm : 2 ≤ m) (hc : Small c) (ha : 0 < a) (hY : 0 ≤ Y) (hq : 0 ≤ q)
    (e : Estimates m c a Y C) (hl : 0 ≤ loss m Y C ∧ loss m Y C < a)
    (b : SingleBudget a S Z Y (2/m) C Γ q slack)
    {P V : Op} (hV : InverseBounds P (T hm hc ha e) V S Z) :
    ∃! x : E, Certified m c x := by
  obtain ⟨x,⟨hx,h0⟩,hu⟩ := uniqueness hm hc ha hY hq e hl.1 b hV
  have hz (s : ℝ) (hs : s ∈ Ioc 0 Real.pi) : H m (graph c x) s (graph c x s) = 0 := by
    let d : PhaseInterval := ⟨s,hs.1.le,hs.2⟩
    have h : traceF m (graph c x) s = 0 := by
      rw [show s = (d:ℝ) from rfl,← evalF hm hc hx d,h0]
      rfl
    exact (div_eq_zero_iff.mp h).resolve_right (den_pos hs).ne'
  refine ⟨x,⟨hx,hz,strict hm (profile hc hx) hz (transversal hm hc e hl.2 hx hz)⟩,?_⟩
  rintro z ⟨h1,h2,_⟩
  apply hu
  refine ⟨h1,Subtype.ext ?_⟩
  ext d
  rw [evalF hm hc h1]
  rcases d.2.1.eq_or_lt with he|hp
  · simp [traceF,den,← he]
  · rw [traceF,h2 d ⟨hp,d.2.2⟩,zero_div]
    rfl

def e3 := Estimates 3 c3 (88/1000) (24/100000000000) 700
def e4 := Estimates 4 c4 (114/1000) (5/10000000000) 330

def T3 (e : e3) := T (m := 3) (c := c3) (a := 88/1000) (Y := 24/100000000000)
  (C := 700) (by decide) c3_sum (by norm_num) e
def T4 (e : e4) := T (m := 4) (c := c4) (a := 114/1000) (Y := 5/10000000000)
  (C := 330) (by decide) c4_sum (by norm_num) e

structure Inputs3 : Prop where
  estimates : e3
  rows : Quadrature M3.mesh_ok (T3 estimates)

structure Inputs4 : Prop where
  estimates : e4
  rows : Quadrature M4.mesh_ok (T4 estimates)

private theorem loss_nonneg (m : ℕ) {Y C : ℝ} (hY : 0 ≤ Y) (hC : 0 ≤ C) :
    0 ≤ loss m Y C := by
  have hr : 0 ≤ radius34 := by norm_num [radius34]
  have hl : 0 ≤ 1 - Real.log radius34 :=
    sub_nonneg.mpr ((Real.log_nonpos hr (by norm_num [radius34])).trans zero_le_one)
  unfold loss
  positivity

theorem three (h : Inputs3) : ∃! x : E, Certified 3 c3 x := by
  obtain ⟨V,hV⟩ := M3.woodbury h.rows
  have hb : SingleBudget (88/1000) (464/100) (771/1000) (24/100000000000)
      (2/((3:ℕ):ℝ)) 700 53 (84/100) (328/100000000000) := by
    rw [show 2/((3:ℕ):ℝ) = 2/3 by norm_num]
    exact m3_rounded_newton_budget
  refine cert (by decide) c3_sum (by norm_num) (by norm_num) (by norm_num) h.estimates
    ⟨loss_nonneg _ (by norm_num) (by norm_num),?_⟩ hb hV
  have hl := radius34_log_upper
  unfold radius34 at hl
  norm_num [loss,radius34]
  linarith [Real.pi_lt_d2]

theorem four (h : Inputs4) : ∃! x : E, Certified 4 c4 x := by
  obtain ⟨V,hV⟩ := M4.woodbury h.rows
  have hb : SingleBudget (114/1000) (415/100) (716/1000) (5/10000000000)
      (2/((4:ℕ):ℝ)) 330 37 (74/100) (75/10000000000) := by
    rw [show 2/((4:ℕ):ℝ) = 1/2 by norm_num]
    exact m4_rounded_newton_budget
  refine cert (by decide) c4_sum (by norm_num) (by norm_num) (by norm_num) h.estimates
    ⟨loss_nonneg _ (by norm_num) (by norm_num),?_⟩ hb hV
  have hl := radius34_log_upper
  unfold radius34 at hl
  norm_num [loss,radius34]
  linarith [Real.pi_lt_d2]

theorem strict34 (h3 : Inputs3) (h4 : Inputs4) (m : ℕ) (hm : m = 3 ∨ m = 4) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω := by
  rcases hm with rfl|rfl
  · obtain ⟨x,hx,_⟩ := three h3
    exact ⟨_,_,hx.2.2⟩
  · obtain ⟨x,hx,_⟩ := four h4
    exact ⟨_,_,hx.2.2⟩

#print axioms three
#print axioms four
#print axioms strict34
end
end VortexM2.Low
