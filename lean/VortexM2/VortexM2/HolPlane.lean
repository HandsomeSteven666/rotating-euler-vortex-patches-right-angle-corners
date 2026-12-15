import VortexM2.HolInputs

open Set MeasureTheory Filter
namespace VortexM2.Hol
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T : ℂ} {f g : ℂ → ℂ}

def plane (u : ℝ) (p q : ℂ) :=
  2*anti u (u*q) - (anti (u-1) (u*q-p) - anti (u-1) (-p)) -
    (anti (u+1) (u*q-p) - anti (u+1) (-p)) - p*(2*term 1 q)

theorem plane_real (u p q : ℝ) : plane u p q = (Primitive.plane p u q : ℂ) := by
  rw [plane,Primitive.plane,Primitive.moved,Primitive.moved]
  simp only [← Complex.ofReal_mul,← Complex.ofReal_sub,← Complex.ofReal_neg,anti_real,
    term_real,one_pow]
  push_cast
  rfl

theorem plane_holo (hf : AnalyticAt ℂ f Z) (hg : AnalyticAt ℂ g Z)
    (h : Inputs u (f Z) (g Z)) : AnalyticAt ℂ (fun z => plane u (f z) (g z)) Z := by
  have hm : AnalyticAt ℂ (fun z => u*g z) Z := analyticAt_const.mul hg
  have hc := (anti_holo h.center).comp (f:=fun z => u*g z) hm
  have hl := (anti_holo h.minus).comp (f:=fun z => u*g z - f z) (hm.sub hf)
  have hr := (anti_holo h.plus).comp (f:=fun z => u*g z - f z) (hm.sub hf)
  have ha := (anti_holo h.left).comp (f:=fun z => -f z) hf.neg
  have hb := (anti_holo h.right).comp (f:=fun z => -f z) hf.neg
  have ht := (term_holo h.last.dom h.last.ne).comp (f:=g) hg
  exact (((analyticAt_const.mul hc).sub (hl.sub ha)).sub (hr.sub hb)).sub
    (hf.mul (analyticAt_const.mul ht))

theorem plane_le (h : Inputs u X Z) : ‖plane u X Z‖ ≤ 3000*R := by
  have he : ‖X*(2*term 1 Z)‖ ≤ 400 := by
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    exact (mul_le_mul h.target (mul_le_mul_of_nonneg_left (term_le h.last) two_pos.le)
      (by positivity) (by norm_num)).trans (by norm_num)
  have hc : ‖2*anti u (u*Z)‖ ≤ 840*R := by
    rw [norm_mul,Complex.norm_ofNat]
    linarith only [anti_le h.center]
  unfold plane
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add hc
      ((norm_sub_le _ _).trans (add_le_add (anti_le h.minus) (anti_le h.left)))))
      ((norm_sub_le _ _).trans (add_le_add (anti_le h.plus) (anti_le h.right))))) he).trans ?_)
  linarith only [big]

end
end VortexM2.Hol
