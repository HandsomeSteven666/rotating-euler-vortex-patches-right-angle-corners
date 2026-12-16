import VortexM2.BoundaryLogDiscreteBands

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector BoundaryLog
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

theorem value_conj (c : ℂ) (r w : ℝ) : value (conj c) r w = value c r w := by
  by_cases h : c.im = 0
  · have he : conj c = c := by apply Complex.ext <;> simp [h]
    rw [he]
  have hn : ((r:ℂ)-c).im ≠ 0 := by simp [h]
  have hl := (Complex.arg_lt_pi_iff.mpr (Or.inr hn)).ne
  have he : ((r:ℂ)^2-w*conj c^2)*Complex.log ((r:ℂ)-conj c) =
      conj (((r:ℂ)^2-w*c^2)*Complex.log ((r:ℂ)-c)) := by
    rw [map_mul,← Complex.log_conj _ hl]
    simp
  rw [value,value,he,Complex.conj_re]

theorem orbit_mirror (hm : 1 ≤ m) (s t r w : ℝ) :
    sweep m (2*Real.pi-s) t r w = sweep m s t r w := by
  have hp : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [sweep,sweep,← Finset.sum_range_reflect
    (fun k => value (Primitive.center m k s t) r w) m]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hj := Finset.mem_range.mp hk
  have he : Orbit.angle m (m-1-k) s = 2*Real.pi-Orbit.angle m k (2*Real.pi-s) := by
    rw [Orbit.angle,Orbit.angle,Nat.cast_sub (by omega : k ≤ m-1),Nat.cast_sub hm,Nat.cast_one]
    field_simp
    ring
  have hv (a : ℝ) : polarUnit (2*Real.pi-a) = conj (polarUnit a) := by
    apply Complex.ext <;> simp [polarUnit,Real.cos_two_pi_sub,Real.sin_two_pi_sub]
  rw [BoundaryLog.center,BoundaryLog.center,he,hv,← Complex.conj_ofReal (rad m t),← map_mul,value_conj,
    Complex.conj_ofReal]

theorem graph_mirror (A : Wall.Poly) (Z : ℂ) :
    Atlas.graph A (2*(Real.pi:ℂ)-Z) = Atlas.graph A Z := by
  have he : complexCenterA (2*(Real.pi:ℂ)-Z) = complexCenterA Z := by
    have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    unfold complexCenterA
    field_simp
    ring
  simp only [Atlas.graph,complexCenterZ,complexCenterArg,he]

end
end VortexM2.PanelTrace
