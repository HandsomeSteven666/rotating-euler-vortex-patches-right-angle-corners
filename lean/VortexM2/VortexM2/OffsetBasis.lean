import VortexM2.OffsetLinear

open Set MeasureTheory Filter
namespace VortexM2.Offset
noncomputable section
open Sector Exchange
variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ} {F P C : ℝ → ℝ}

open Margin (w)

def basis (j : ℕ) (t : ℝ) :=
  chebEval j (Dozen.arg t) / (1024*(t+1/4)^2)

def coeff (i : Dozen.Id) (j : ℕ) : ℝ := ((Dozen.data.getD i []).getD j 0 : ℝ)

def collect (i : Dozen.Id) (G : ℕ → ℝ) := ∑ j ∈ Finset.range 8, coeff i j * G j

theorem basis_cont (j : ℕ) : ContinuousOn (basis j) (Icc 0 Real.pi) := by
  have hc : ContinuousOn Dozen.arg (Icc 0 Real.pi) :=
    (continuousOn_const.mul Dozen.coord_cont).sub continuousOn_const
  apply ((chebEval_continuous j).comp_continuousOn hc).div (continuousOn_const.mul
    ((continuousOn_id.add continuousOn_const).pow 2))
  intro t ht
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (Dozen.shifted ht).ne')

theorem expand (i : Dozen.Id) (s : ℝ) :
    Dozen.ratio i s = collect i (fun j => basis j s) := by
  rw [Dozen.ratio,Dozen.poly,Finset.sum_div,collect]
  exact Finset.sum_congr rfl fun _ _ => mul_div_assoc _ _ _

theorem collect_moment (i : Dozen.Id) (hc : Continuous C) :
    moment (Dozen.ratio i) C = collect i (fun j => moment (basis j) C) := by
  have hi (j : ℕ) : Integrable (fun t => coeff i j * (basis j t*C t)) phaseMeasure :=
    (((basis_cont j).mul hc.continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _
  have he : (fun t => Dozen.ratio i t * C t) =
      fun t => ∑ j ∈ Finset.range 8, coeff i j * (basis j t*C t) := by
    funext t
    rw [expand,collect,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  unfold collect moment mass
  rw [he,integral_finset_sum _ (fun j _ => hi j)]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

theorem collect_remainder (i : Dozen.Id) (s t : ℝ) :
    remainder 2 Scalar.old (Dozen.ratio i) s t =
      collect i (fun j => remainder 2 Scalar.old (basis j) s t) := by
  unfold remainder changeWeight
  rw [expand,expand]
  simp only [collect,Finset.sum_mul,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Sixteen shared basis moments and two common integrals for all twelve columns. -/
def fixed2 (i : Dozen.Id) (s : ℝ) :=
  linear 2 Scalar.old (Dozen.ratio i) s (mass2 i) (mass (w 2 Scalar.old))
    (mass (radial 2 Scalar.old)) (collect i (fun j => moment (basis j) Scalar.old))
    (collect i (fun j => moment (basis j) (vertical 2 Scalar.old)))

def fixed3 (s : ℝ) := fixed 3 Solo.F Solo.ratio s mass3

theorem fixed_two (i : Dozen.Id) (s : ℝ) :
    fixed 2 Scalar.old (Dozen.ratio i) s (mass (Dozen.ratio i)) = fixed2 i s := by
  have hc : Continuous Scalar.old := clampedCandidate_continuous oldCoefficients
  rw [fixed,mass_two,collect_moment i hc,collect_moment i (vertical_cont 2 hc),fixed2]

theorem fixed_three (s : ℝ) : fixed 3 Solo.F Solo.ratio s (mass Solo.ratio) = fixed3 s := by
  rw [mass_three,fixed3]

end
end VortexM2.Offset
