import VortexM2.GradedTransport

open Set MeasureTheory Filter
namespace VortexM2.Graded
noncomputable section
open Sector BoundaryLog
variable {d s t a b c r L M x y z u v h e : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}

def bend (d : ℝ) := min (2*d) (top d)

/-- One common mesh for all four changes of variables.
The last contribution vanishes automatically if the upper strip is empty. -/
def pull (F : ℝ → ℝ) (d x : ℝ) :=
  power F 0 (d/2) x + power F d (d/2) x +
  power F d (bend d) x + expo F (bend d) (top d) x

theorem chain {H : ℝ → ℝ} (hg : Transport F G a b) (hh : Transport F H b c)
    (hi : IntervalIntegrable F volume a b) (hj : IntervalIntegrable F volume b c) :
    Transport F (fun x => G x+H x) a c := by
  refine ⟨hg.1.add hh.1,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj,hg.2,hh.2,
    intervalIntegral.integral_add hg.1 hh.1]

theorem transform (hd : d ∈ Ioc 0 Real.pi)
    (hi : ∀ a b, 0 ≤ a → a ≤ b → b ≤ top d → IntervalIntegrable F volume a b) :
    Transport F (pull F d) 0 (top d) := by
  have hl : d ≤ bend d := le_min (by linarith only [hd.1]) ((trim hd).right.trans (trim hd).inside)
  have hu : bend d ≤ top d := min_le_right _ _
  have hp := half_pos hd.1
  have hh : d/2 ≤ d := by linarith only [hp]
  have h1 := hi 0 _ le_rfl hp.le (hh.trans (hl.trans hu))
  have h2 := hi _ _ hp.le hh (hl.trans hu)
  have h3 := hi _ _ hd.1.le hl hu
  have h4 := hi _ _ (hd.1.le.trans hl) hu le_rfl
  exact chain (chain (chain (up hp.le h1) (down hh h2) h1 h2) (up hl h3)
    (h1.trans h2) h3) (tail (hd.1.trans_le hl) hu h4) ((h1.trans h2).trans h3) h4

def density (m : ℕ) (F : ℝ → ℝ) (d : ℝ) := pull (shortDensity m F d) d

theorem identity (hm : 2 ≤ m) (hf : Bridge.Frame P F M) (hd : d ∈ Ioc 0 Real.pi) :
    IntervalIntegrable (density m F d) volume 0 1 ∧
    short m F d = ∫ x in (0:ℝ)..1, density m F d x := by
  rw [BoundaryLog.short_interval hd]
  exact transform hd (fun _ _ => short_i hm hf hd)

def mesh : Grid 0 1 where
  count := 12
  edge i := (i:ℝ)/12
  start := by norm_num
  stop := by norm_num
  order := fun _ _ hi => div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) (by norm_num)

def value (m : ℕ) (F : ℝ → ℝ) (d : ℝ) := mesh.eval (density m F d)

theorem price (hm : 2 ≤ m) (hf : Bridge.Frame P F M) (hd : d ∈ Ioc 0 Real.pi)
    (he : mesh.LocalBound (density m F d) e) :
    |short m F d - value m F d| ≤ e := by
  obtain ⟨hi,hh⟩ := identity hm hf hd
  rw [hh,value]
  refine (mesh.integrate ?_ he).trans_eq (by ring)
  intro l r hl hr hu
  apply hi.mono_set
  rw [uIcc_of_le hr,uIcc_of_le zero_le_one]
  exact Icc_subset_Icc hl hu

end
end VortexM2.Graded
