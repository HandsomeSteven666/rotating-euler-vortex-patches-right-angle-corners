import VortexM2.ContactTail
import VortexM2.VerticalTheorem

open Set MeasureTheory
namespace VortexM2.Cell
open Band Sector Source
noncomputable section
variable {m : ℕ} {a c d t x y : ℝ} {G : ℝ → ℝ}
theorem down (hm : 1 ≤ m) (hd : d ∈ Tiny) (hg : G ∈ band m) (e : Tail m)
    (hx : (37/50)*d ≤ x) (hy : y ≤ (63/50)*d) (h : x ≤ y) :
    scaled m G d y - scaled m G d x ≤ -(32/25*d)*(y-x)*Real.exp (rate m*x) := by
  have hp : 0 < x := (mul_pos (by norm_num) hd.1).trans_le hx
  have hf (u : ℝ) (hu : u ∈ Icc x y) :=
    scaled_deriv hm (walls m) hg ⟨hd.1.le,(tiny_phase hd).2⟩ (hp.trans_le hu.1)
  rw [mul_right_comm]
  apply (convex_Icc x y).image_sub_le_mul_sub_of_deriv_le
    (fun v hv => (hf v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hf v (interior_subset hv)).differentiableAt.differentiableWithinAt)
    _ x (left_mem_Icc.mpr h) y (right_mem_Icc.mpr h) h
  intro u hu
  have hv : u ∈ Icc x y := interior_subset hu
  have hb := minorant_bound hd hg (e.slope d hd u ⟨hx.trans hv.1,hv.2.trans hy⟩)
  rw [(hf u hv).deriv,neg_mul,neg_le_neg_iff,mul_comm (32/25*d)]
  exact mul_le_mul (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hv.1 (rate_pos hm).le)) hb
      (mul_nonneg (by norm_num) hd.1.le) (Real.exp_pos _).le

theorem tail_signs (hm : 5 ≤ m) (e : Tail m) (hd : d ∈ Tiny) : Signs m d := by
  intro G hg
  have hm' : 1 ≤ m := by omega
  have hb : rate m ≤ 2/5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (show (5:ℝ) ≤ m by exact_mod_cast hm)
  obtain ⟨hl,hu⟩ := Wall.targets (Wall.bounds m) hd
  obtain ⟨ha,hc⟩ := diag hm hd hg e
  have hh := endpoint_tail_vertical_ode_closure (rate_pos hm') hb hd.1 hd.2
    hl.1 hl.2 hu.1 hu.2 ha hc
    (down hm' hd hg e hl.1 (by linarith [hd.1]) (by linarith [hd.1,hl.2]))
    (down hm' hd hg e (by linarith [hd.1]) hu.2 (by linarith [hd.1,hu.1]))
  exact ⟨lt_of_lt_of_le (mul_pos (by norm_num) (sq_pos_of_pos hd.1)) hh.2.1,
    lt_of_le_of_lt hh.2.2.2 (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hd.1))⟩

theorem wall_contact (hm : 5 ≤ m) (e : Cells m) (p : Tail m) :
    Band.Contact m (bot m) (top m) := by
  have hs (d : ℝ) (hd : d ∈ Ioc 0 Real.pi) : Signs m d := by
    rcases le_total d (Real.exp (-20)) with h|h
    · exact tail_signs hm p ⟨hd.1,h⟩
    exact mesh_ok (by omega) e ⟨h,hd.2⟩
  exact ⟨fun G hg d hd hx => by rw [hx]; exact (hs d hd G hg).1,
    fun G hg d hd hx => by rw [hx]; exact (hs d hd G hg).2⟩

theorem closed (hm : 5 ≤ m) (hu : m ≤ 8) (e : Cells m) (p : Tail m) :
    Vertical.Walls m (bot m) (top m) (capFor m) (7/5) := by
  rw [capFor,if_pos hu]
  exact ⟨walls m,wall_contact hm e p,Wall.linear (Wall.bounds m)⟩

theorem existence (hm : 5 ≤ m) (hu : m ≤ 8) (e : Cells m) (p : Tail m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ 1/4 < Ω :=
  Vertical.existence hm (closed hm hu e p)

#print axioms down
#print axioms tail_signs
#print axioms existence

end
end VortexM2.Cell
