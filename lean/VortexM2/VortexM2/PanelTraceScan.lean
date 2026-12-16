import VortexM2.PanelTraceHorner
import VortexM2.AtlasPrice

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open Density (pack mass half radix last high)
open Atlas (base vector)
open Wall (Poly)

variable {i : ℕ}

set_option maxRecDepth 8192 in
theorem scan_sound (n : ℕ) (hm : mass A < half) (hp : ((scan i n (pack A)).1:ℤ) < half)
    (hz : ‖Z‖ ≤ reach i) (hx : ‖X‖ ≤ reach i) :
    Envelope A Z X (scan i n (pack A)) := by
  induction n generalizing A with
  | zero =>
    apply empty_envelope
    apply Density.zero hm
    by_contra he
    simp only [scan,if_neg he,Int.toNat_of_nonneg Density.radix_pos.le] at hp
    rw [radix] at hp
    linarith only [hp,Density.half_pos]
  | succ n ih =>
    cases A with
    | nil => exact empty_envelope rfl _ _ _
    | cons a A =>
      obtain ⟨hl,hh⟩ := Density.read hm
      simp only [scan,hl,hh] at hp ⊢
      have hu := round_grows i (scan i n (pack A)).1
      exact (ih (Density.drop hm) (by omega)).step hz hx a

theorem scan_vector (ht : Atlas.test A = true) (hb : bends A = true) (hi : i ≤ 16)
    (hz : ‖Z‖ ≤ reach i) (hx : ‖X‖ ≤ reach i) :
    ∃ p : ℕ × ℕ × ℕ, Envelope (vector A i) Z X p ∧
      (p.2.1:ℝ) ≤ 3*(Atlas.radius i:ℝ)*(base A:ℝ) ∧
      96*(p.2.2:ℝ) ≤ 56*(Atlas.radius i:ℝ)^2*(base A:ℝ) := by
  simp only [bends,List.all_eq_true,List.mem_range] at hb
  have he := hb i (by omega)
  simp only [curve,Bool.and_eq_true,decide_eq_true_eq,← Atlas.pack_vector] at he
  simp only [Atlas.test,Bool.and_eq_true,decide_eq_true_eq] at ht
  refine ⟨_,scan_sound _ ((Atlas.vector_cost hi _).trans_lt ht.1) he.1.1 hz hx,?_,?_⟩
  · exact_mod_cast he.1.2
  exact_mod_cast he.2

end
end VortexM2.PanelTrace
