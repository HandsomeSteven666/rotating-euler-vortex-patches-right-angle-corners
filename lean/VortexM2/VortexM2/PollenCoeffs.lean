import VortexM2.PollenSum

open Filter Set
namespace VortexM2.Pollen
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Bud (angle approx)
open BoundaryLog (unitStep width target)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Sap (coeffs curve)
open Grove (vec)
def ok (m i n : ℕ) := decide (Density.mass (coeffs m n i) ≤ 32*2^(101-3*n))

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option Elab.async false

theorem ok₂ : (List.range 10).all (fun i => (List.range 10).all (ok 2 i)) = true := by
  decide +kernel
theorem ok₃ : (List.range 10).all (fun i => (List.range 10).all (ok 3 i)) = true := by
  decide +kernel

theorem size (hm : m ∈ Icc 2 3) (hi : i < 10) (hn : n < 10) :
    (Density.mass (coeffs m n i):ℝ) ≤ 32*2^(101-3*n) := by
  have he : (List.range 10).all (fun i => (List.range 10).all (ok m i)) = true := by
    have hv : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm; omega
    rcases hv with rfl|rfl
    · exact ok₂
    · exact ok₃
  have hv := List.all_eq_true.mp (List.all_eq_true.mp he _ (List.mem_range.mpr hi)) _
    (List.mem_range.mpr hn)
  rw [ok,decide_eq_true_eq] at hv
  exact_mod_cast hv

theorem vector_size (hm : m ∈ Icc 2 3) (hi : i < 10)
    (ht : t ∈ Icc (knot i) (knot (i+1))) (hn : n < 10) : |vec m i t n| ≤ 32 := by
  rw [vec,if_pos hn,curve,Sap.segment,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,
    Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X,
    Polynomial.eval_C,Polynomial.eval_one]
  change |1/2^(101-3*n)*(terms 0 (coeffs m n i)).eval (position i t)| ≤ 32
  rw [one_div,inv_mul_eq_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^(101-3*n)),
    div_le_iff₀ (by positivity)]
  exact (Sepal.bound _ _ (Frond.position_mem ht)).trans (size hm hi hn)

def sampledSin (m i : ℕ) (t : ℝ) :=
  if m = 2 then -2*(Stem.vector 2 0 i t).im else 0

theorem sine (hi : i < 10) (ht : t ∈ Icc (knot i) (knot (i+1))) (m : ℕ) :
    |Sap.zero m (Grove.angle t)-sampledSin m i t| ≤ 1/2^84 := by
  have hh := Stem.vector_correct (m:=2) ⟨le_rfl,by decide⟩ hi (j:=0) (by decide) ht
  have hu := (Complex.abs_im_le_norm _).trans hh
  rw [Complex.sub_im,Stem.trueValue,Stem.phase,Orbit.angle,
    show 2*((2*Real.pi*(↑(0:ℕ):ℝ)+Grove.angle t)/↑(2:ℕ)) = Grove.angle t by push_cast;ring,
    polarUnit] at hu
  have he : (i:ℝ) ≤ 10 := by exact_mod_cast hi.le
  unfold Sap.zero sampledSin
  split
  · rw [← mul_sub,abs_mul,abs_sub_comm (Real.sin _)]
    norm_num
    linarith only [hu,he]
  · norm_num

end
end VortexM2.Pollen
