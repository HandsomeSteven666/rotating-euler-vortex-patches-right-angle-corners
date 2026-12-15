import VortexM2.WindowAssemble

open Set MeasureTheory Filter
namespace VortexM2.Window
noncomputable section
open Sector Bridge Primitive
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
variable {G P : ℝ → ℝ} {Y M : ℝ}

def samples (P : ℝ → ℝ) (z : ℝ) := folded (sectionAt P z)

def model (m : ℕ) (P G : ℝ → ℝ) (z : ℝ) :=
  (∫ u in (1:ℝ)..2, samples P z u) + (Tail.rate m * Primitive.area m G Tail.cut +
    polynomial P z + (1-(mellinQ P z)^2)*codeB m P G z)

theorem samples_int (hg : Frame P G Y) (hz : z ∈ Flat.chart) :
    IntervalIntegrable (samples P z) volume 1 2 :=
  (assembled (integrable hg hz)).1

theorem budget (hg : Frame P G Y) (m : ℕ) (hz : z ∈ Flat.chart) :
    |Primitive.model m P G z - model m P G z| ≤ 3/10^12 := by
  rw [Primitive.model,model,samples,(assembled (integrable hg hz)).2,add_sub_add_right_eq_sub]
  exact gap_error hg hz

def Check (m : ℕ) (P G : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∀ z ∈ Flat.chart, |model m P G z| ≤ 1500*ε

def Trace (m : ℕ) (P G : ℝ → ℝ) (ε : ℝ) : Prop :=
  Primitive.Bands m G ε ∧ Check m P G ε

theorem check {ε : ℝ} (hg : Frame P G Y) (he : residualCap ≤ ε) (h : Check m P G ε) :
    Primitive.Check m P G ε := by
  intro z hz
  have hb : |Primitive.model m P G z| ≤ 3/10^12 + 1500*ε := by
    have hx := (abs_add_le _ _).trans (add_le_add (budget hg m hz) (h z hz))
    rwa [sub_add_cancel] at hx
  rw [abs_mul,abs_of_pos hz.1]
  refine (mul_le_mul_of_nonneg_right hz.2 (abs_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 1/127)).trans ?_)
  unfold residualCap at he
  linarith only [he]

theorem trace {ε : ℝ} (hg : Frame P G Y) (he : residualCap ≤ ε) (h : Trace m P G ε) :
    Primitive.Trace m P G ε := ⟨h.1,check hg he h.2⟩

end
end VortexM2.Window
