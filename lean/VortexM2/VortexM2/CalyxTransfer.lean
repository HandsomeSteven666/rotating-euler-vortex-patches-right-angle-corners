import VortexM2.CalyxEngine

open Filter Set
namespace VortexM2.Calyx
noncomputable section
open Sector
open Stem (code rate poly evaluated slope coeff frequency first finish unit)
open Wall (Poly)
open Bud (scalar scalar_ok)
open Graded (place table codes edge)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

theorem polynomial (p : Poly) (i : ℕ) (x : ℝ) :
    PanelTrace.polynomial i p x = (terms i p).eval x / 10^19 := by
  induction p generalizing i with
  | nil => simp [PanelTrace.polynomial,terms]
  | cons a p ih =>
    rw [PanelTrace.polynomial,terms,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      ← chebEval_eq_poly,ih]
    ring

theorem table_eq (m i : ℕ) (x : ℝ) : table m i x = value (codes m i) 84 x := by
  rw [table,Graded.polynomial,polynomial,value]
  ring

variable {q : Chart} {B₀ : Bundle}

theorem table_fit (h : Align q i j) (hc : validTable m i q B₀ = true)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) (ht : q.time y = place i x-1) :
    |table m i x-image B₀.tab y| ≤ 1/2^81 := by
  rw [table_eq]
  rw [validTable,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact replace_arg hc.2 hc.1 hx hy (h.mem hy) (h.near hy ht)

def signal (m j : ℕ) (t : ℝ) := (Petal.vector m j t).im

theorem rotation_fit (h : Align q i j) (hc : validRot m j q B₀ = true)
    (hy : y ∈ Icc (-1:ℝ) 1) : |signal m j (q.time y)-image B₀.rot y| ≤ 1/2^82 := by
  unfold signal
  simp only [Petal.vector,Petal.evaluated,Petal.poly,h.local_time]
  exact sound hc hy

theorem base_eq (m i j : ℕ) (x : ℝ) :
    Pollen.base m i j (entry m) x = table m i x+
      (signal m j (place i x-1))^2*BoundaryLog.target m (entry m) := by
  rw [Pollen.base,Pollen.gain,Pollen.estimate,signal,
    show (24:ℂ) = (↑(24:ℝ):ℂ) by norm_num,Complex.div_ofReal_im,Complex.conj_im]
  ring

theorem size_rate (hm : m ∈ Icc 2 3) : |BoundaryLog.target m (entry m)| ≤ 8 := by
  have he : m = 2 ∨ m = 3 := by obtain ⟨_,_⟩ := hm; omega
  rcases he with rfl|rfl
  · exact Pollen.rate2
  · exact Pollen.rate3

theorem replace_square (hu : |x| ≤ 4) (he : |x-y| ≤ 1/2^82) (ha : |a| ≤ 8) :
    |x^2*a-y^2*a| ≤ 1/2^75 := by
  have hh := abs_le.mp hu
  have hv := abs_le.mp he
  have hx : |x+y| ≤ 9 := by
    rw [abs_le]
    constructor <;> linarith only [hh.1,hh.2,hv.1,hv.2]
  rw [← sub_mul,sq_sub_sq,abs_mul,abs_mul]
  have hl := mul_le_mul hx he (abs_nonneg _) (by norm_num)
  exact (mul_le_mul hl ha (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem error (hm : m ∈ Icc 2 3) (hj : j < 10) (h : Align q i j)
    (hc : test m i j q B₀ = true)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) (ht : q.time y = place i x-1)
    (hj' : place i x-1 ∈ Icc (knot j) (knot (j+1))) :
    |Pollen.base m i j (entry m) x-total m B₀ y| ≤ 1/2^74 := by
  simp only [test,Bool.and_eq_true] at hc
  have hv := rotation_fit h hc.1.2 hy
  rw [ht] at hv
  have hu : |signal m j (place i x-1)| ≤ 4 :=
    (Complex.abs_im_le_norm _).trans (Petal.vector_bound hm hj hj')
  rw [base_eq,total,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (table_fit h hc.1.1 hx hy ht)
    (replace_square hu hv (size_rate hm))).trans (by norm_num))

end
end VortexM2.Calyx
