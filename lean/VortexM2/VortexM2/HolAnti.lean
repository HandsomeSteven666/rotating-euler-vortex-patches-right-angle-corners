import VortexM2.HolLog

open Set MeasureTheory Filter
namespace VortexM2.Hol
noncomputable section
open Sector Bridge
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open Wall (Poly)
variable {A H : Poly} {X Z V T : ℂ} {f g : ℂ → ℂ}

def anti (a : ℝ) (X : ℂ) :=
  X * term a X - 2*X + 2*(a:ℂ)*Complex.arctan (X/a)

theorem anti_holo (h : Fit a X) : AnalyticAt ℂ (anti a) X := by
  have ha : (a:ℂ) ≠ 0 := by exact_mod_cast h.ne
  have hf : AnalyticAt ℂ (fun z : ℂ => z/a) X := analyticAt_id.div analyticAt_const ha
  exact ((analyticAt_id.mul (term_holo h.dom h.ne)).sub
    (analyticAt_const.mul analyticAt_id)).add
    (analyticAt_const.mul ((atan_holo (h.dom.div a)).comp (f:=fun z : ℂ => z/a) hf))

theorem anti_le (h : Fit a X) : ‖anti a X‖ ≤ 420*R := by
  unfold anti
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
  have hp := rp
  calc
    _ ≤ 4*R * 100 + 2*(4*R) + 2*(2*R)*3 := by
      gcongr
      · exact h.size
      · exact term_le h
      · exact h.size
      · exact h.hi
      · exact atan_le (h.dom.div a)
    _ = _ := by ring

theorem term_real (a x : ℝ) : term a x = (Real.log (a^2+x^2) : ℂ) := by
  rw [term,Complex.ofReal_log (by positivity)]
  push_cast
  rfl

theorem anti_real (a x : ℝ) : anti a x = (Primitive.logAnti a x : ℂ) := by
  rw [anti,term_real,Primitive.logAnti]
  push_cast
  rfl

end
end VortexM2.Hol
