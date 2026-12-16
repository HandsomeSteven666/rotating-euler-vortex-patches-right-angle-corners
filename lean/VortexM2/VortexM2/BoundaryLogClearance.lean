import VortexM2.BoundaryLogRadiusFloor
import VortexM2.BoundaryLogRetained

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

def Clear (a : ℝ) (z : ℂ) : Prop := ∀ x : ℝ, 0 ≤ x → a ≤ ‖z+x‖

theorem Clear.norm_le (h : Clear a z) : a ≤ ‖z‖ := by
  simpa only [Complex.ofReal_zero,add_zero] using h 0 le_rfl

theorem Clear.slit (h : Clear a z) (hv : ‖v-z‖ < a) : v ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! hn
  have hl := h (-v.re) (neg_nonneg.mpr hn.1)
  have he : ((-v.re:ℝ):ℂ) = -v := by
    apply Complex.ext <;> simp [hn.2]
  rw [he,← sub_eq_add_neg,norm_sub_rev] at hl
  exact (not_lt.mpr hl) hv

theorem center_clear (hm : m ∈ Icc 2 3) (hd : 0 < d) (ht : t ≤ 5*Real.pi)
    (hx : Away (pad d) x) (hr : 0 ≤ r) (k : ℕ) :
    Clear (d/2^100) ((r:ℂ)-Primitive.center m k x t) := by
  intro a ha
  have he := center_floor hm hd ht hx (add_nonneg hr ha) k
  rw [Complex.ofReal_add,add_sub_right_comm] at he
  exact he

theorem clearance (hm : m ∈ Icc 2 3) (hf : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi)
    (hs : Retained d s) (k : ℕ) :
    let c := polarUnit (Orbit.angle m k s)
    let u := mfoldPolarPoint m d (F d)
    let z := (rad m (F s):ℂ)
    Clear (d/2^100) (z-c) ∧ Clear (d/2^100) (z-u*c) ∧ Clear (d/2^100) (z-conj u*c) := by
  obtain ⟨h,h1,h2⟩ := hs.gaps hd
  have hr : 0 ≤ rad m (F s) := (Real.exp_pos _).le
  have ht := (hf.cap d hd).2.2.trans (mul_le_mul_of_nonneg_left hd.2 (by norm_num))
  have ha := center_clear hm hd.1 (by positivity : 0 ≤ 5*Real.pi) h hr k
  have hb := center_clear hm hd.1 ht h2 hr k
  have hc := center_clear hm hd.1 ht h1 hr k
  rw [Orbit.center_eq] at ha
  rw [shifted] at hb
  rw [reversed] at hc
  exact ⟨ha,hb,hc⟩

end
end VortexM2.BoundaryLog
