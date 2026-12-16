import VortexM2.BoundaryLogShortBound

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

def pad (d : ℝ) := d/2^80
def low (d : ℝ) := d-pad d
def high (d : ℝ) := min (d+pad d) Real.pi
def top (d : ℝ) := min (96*d) Real.pi

theorem pad_pos (hd : 0 < d) : 0 < pad d := by unfold pad;positivity

theorem pad_half (hd : 0 < d) : pad d < d/2 := by
  unfold pad
  linarith only [hd]

structure Trim (d : ℝ) : Prop where
  first : 0 < pad d
  apart : pad d < low d
  left : low d < d
  right : d ≤ high d
  inside : high d ≤ top d
  phase : top d ≤ Real.pi

theorem trim (hd : d ∈ Ioc 0 Real.pi) : Trim d := by
  have hh := pad_half hd.1
  have hp := pad_pos hd.1
  exact ⟨hp,by unfold low;linarith only [hh],by unfold low;linarith only [hp],
    le_min (by linarith only [hp]) hd.2, min_le_min_right _
      (by linarith only [hh,hd.1]), min_le_right _ _⟩

theorem short_interval (hd : d ∈ Ioc 0 Real.pi) (m : ℕ) (F : ℝ → ℝ) :
    short m F d = ∫ s in (0:ℝ)..top d, shortDensity m F d s := by
  have hp : 0 ≤ top d := le_min (by linarith only [hd.1]) Real.pi_pos.le
  have he : Iic (96*d) ∩ Ioc 0 Real.pi = Ioc 0 (top d) := by
    ext s
    simp only [mem_inter_iff,mem_Iic,mem_Ioc,top,le_min_iff]
    tauto
  rw [short,phaseMeasure,Measure.restrict_restrict measurableSet_Iic,he,
    intervalIntegral.integral_of_le hp]

theorem short_i (hm : 2 ≤ m) (hf : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi)
    (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ top d) :
    IntervalIntegrable (shortDensity m F d) volume a b := by
  have hi : IntegrableOn (pureDensity m 0 F d) (Ioc 0 Real.pi) volume :=
    (split_area hm hf hd 0).1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  refine (hi.mono_set (Ioc_subset_Ioc ha (hc.trans (trim hd).phase))).congr_fun ?_ measurableSet_Ioc
  intro s hs
  have hl := hs.2.trans (hc.trans (min_le_left _ _))
  simp only [pureDensity,if_neg (not_lt.mpr hl),shortDensity]

end
end VortexM2.BoundaryLog
