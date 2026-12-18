import VortexM2.BoughChunk

open Set MeasureTheory Filter
namespace VortexM2.Bough
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Canopy (axis one Site)

def scale (m : ℕ) (Z : ℂ) := Real.pi * Complex.exp (1-Z)/(m:ℂ)

theorem tiny (hm : m ∈ Icc 2 3) (hz : 14 ≤ Z.re) : Tiny (scale m Z) := by
  have hp : 1 ≤ m := le_trans (by decide) hm.1
  have hu : (1:ℝ) ≤ m := by exact_mod_cast hp
  have he : (m:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hp).ne'
  unfold scale
  refine ⟨div_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_pos.ne') (Complex.exp_ne_zero _)) he,?_⟩
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
    Complex.norm_natCast,div_le_iff₀ (by linarith only [hu])]
  have ht := mul_le_mul Real.pi_lt_four.le (exp_small hz) (norm_nonneg _) (by norm_num)
  linarith only [hu,ht]

def leaf (A : Wall.Poly) (m k : ℕ) (x p : ℝ) (Z : ℂ) :=
  chunk (scale m Z) (Lens.root m k) (-lift A x Z) (axis p-lift A 1 Z) (axis x)

def total (A : Wall.Poly) (m : ℕ) (x : ℝ) (Z : ℂ) :=
  ∑ k ∈ Finset.range m, (leaf A m k x (x+1) Z + leaf A m k x (x-1) Z)

theorem root (hm : m ∈ Icc 2 3) (hk : k < m) : Root (Lens.root m k) :=
  ⟨Lens.root_norm m k,Lens.root_cases hm hk⟩

theorem leaf_bound (ht : audit A = true) (hm : m ∈ Icc 2 3) (hk : k < m)
    (hx : Site x) (hz : 14 ≤ Z.re) (ha : |x-1| ≤ |p|) (hb : |p| ≤ 97) :
    AnalyticAt ℂ (leaf A m k x p) Z ∧ ‖leaf A m k x p Z‖ ≤ 2^19 := by
  have h1 : AnalyticAt ℂ (fun W => -lift A x W) Z := (analytic hx.range hz A).neg
  have h2 : AnalyticAt ℂ (fun W => axis p-lift A 1 W) Z :=
    analyticAt_const.sub (analytic one hz A)
  have h3 : AnalyticAt ℂ (fun _ : ℂ => axis x) Z := analyticAt_const
  have h4 : AnalyticAt ℂ (scale m) Z := by
    have hp : 0 < m := lt_of_lt_of_le (by decide) hm.1
    exact (analyticAt_const.mul (analyticAt_const.sub analyticAt_id).cexp).div
      analyticAt_const (by exact_mod_cast hp.ne')
  have hu := tiny hm hz
  have hw := root hm hk
  have hs := side_apart ht hx hz ha hb
  have hd := base_apart ht hx hz
  exact ⟨chunk_holo hw hu hs hd h4 h1 h2 h3,chunk_bound hw hu hs hd⟩

theorem total_bound (ht : audit A = true) (hm : m ∈ Icc 2 3) (hx : Site x) (hz : 14 ≤ Z.re) :
    AnalyticAt ℂ (total A m x) Z ∧ ‖total A m x Z‖ ≤ 2^22 := by
  have hp : |x-1| ≤ |x+1| := by
    rw [abs_of_pos (add_pos hx.range.1 zero_lt_one),abs_le]
    constructor <;> linarith only [hx.range.1]
  have hu : |x+1| ≤ 97 := by
    rw [abs_of_pos (add_pos hx.range.1 zero_lt_one)]
    linarith only [hx.range.2]
  have h1 (k) (hk : k ∈ Finset.range m) := leaf_bound ht hm (Finset.mem_range.mp hk) hx hz hp hu
  have h2 (k) (hk : k ∈ Finset.range m) :=
    leaf_bound ht hm (Finset.mem_range.mp hk) hx hz le_rfl (hp.trans hu)
  refine ⟨Finset.analyticAt_sum (Finset.range m) (fun k hk => ((h1 k hk).1.add (h2 k hk).1)),?_⟩
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k hk =>
    (norm_add_le _ _).trans (add_le_add (h1 k hk).2 (h2 k hk).2))).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have he : (m:ℝ) ≤ 3 := by exact_mod_cast hm.2
  linarith only [he]

end
end VortexM2.Bough
