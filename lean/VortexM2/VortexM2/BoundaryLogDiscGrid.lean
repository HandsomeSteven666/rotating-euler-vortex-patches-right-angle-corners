import VortexM2.BoundaryLogGaussDisc

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

def ruleCost : ℝ := 1/10^21
def densityCost (d : ℝ) := ruleCost/(96*d)

theorem densityCost_pos (hd : 0 < d) : 0 < densityCost d := by
  unfold densityCost ruleCost
  positivity

theorem densityCost_eq (hd : 0 < d) : 96*d*densityCost d = ruleCost := by
  unfold densityCost
  field_simp

theorem disc_budget (hd : 1/2^300 ≤ d/2^100) :
    8/32^64*(2^24/d^2) ≤ densityCost d := by
  have hh : 1/2^200 ≤ d := by linarith only [hd]
  have hp : 0 < d := lt_of_lt_of_le (by positivity) hh
  rw [densityCost,le_div_iff₀ (by positivity)]
  calc
    _ = (8/32^64*2^24*96)/d := by field_simp;ring
    _ ≤ _ := by rw [div_le_iff₀ hp,ruleCost];linarith only [hh]

def Grid.Cover (q : Grid a b) (G : ℝ → ℝ) (d : ℝ) : Prop :=
  ∀ i < q.count, 0 < q.width i →
    ∃ R B : ℝ, 2 ≤ R ∧ Disc G (q.edge i) (q.width i) R B ∧ 8/R^64*B ≤ densityCost d

theorem Grid.of_cover (q : Grid a b) (he : q.Cover F d) : q.LocalBound F (densityCost d) := by
  intro i hi hh
  obtain ⟨R,B,hr,hg,hb⟩ := he i hi hh
  have h := hg.cost hr hh
  rw [q.last] at h
  exact h.trans (mul_le_mul_of_nonneg_left hb hh.le)

def Grids.Cover (p : Grids d) (G : ℝ → ℝ) :=
  p.first.Cover G d ∧ p.second.Cover G d

theorem Grids.of_cover (p : Grids d) (he : p.Cover F) : p.LocalBound F (densityCost d) :=
  ⟨p.first.of_cover he.1,p.second.of_cover he.2⟩

theorem Grids.rule_error (p : Grids d) (hm : 2 ≤ m) (hf : Bridge.Frame P F y)
    (hd : d ∈ Ioc 0 Real.pi) (he : p.Cover (shortDensity m F d)) :
    |trimmed m F d - p.eval (shortDensity m F d)| ≤ ruleCost := by
  exact (p.integrate hm hf hd (densityCost_pos hd.1).le (p.of_cover he)).trans_eq
    (densityCost_eq hd.1)

end
end VortexM2.BoundaryLog
