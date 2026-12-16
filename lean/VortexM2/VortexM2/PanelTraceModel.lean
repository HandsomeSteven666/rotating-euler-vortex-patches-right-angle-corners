import VortexM2.PanelTraceLayout

open Set MeasureTheory Filter
namespace VortexM2.PanelTrace
noncomputable section
open Sector
open Primitive (rad)
open scoped ComplexConjugate

variable {d t s r y b x w a h u v L : ℝ} {m k n j : ℕ} {F P : ℝ → ℝ} {A : Wall.Poly}
variable {Z X Y U V c z : ℂ} {M : ℝ}

open RootGrid
variable {B η δ ε : ℝ} {α : ℤ} {p : List ℤ}

/-- Integers here are in units of 10⁻¹⁹. -/
def polynomial : ℕ → List ℤ → ℝ → ℝ
  | _, [], _ => 0
  | i, a::p, x => (a:ℝ)/10^19 * chebEval i x + polynomial (i+1) p x

theorem poly_le (p : List ℤ) (hx : x ∈ Icc (-1:ℝ) 1) (k : ℕ) :
    |polynomial k p x| ≤ (Density.mass p:ℝ)/10^19 := by
  induction p generalizing k with
  | nil => simp [polynomial,Density.mass]
  | cons a p ih =>
    rw [polynomial,Density.mass,Int.cast_add,Int.cast_natCast,Int.cast_natAbs,Int.cast_abs,
      add_div]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih _))
    rw [abs_mul,abs_div,abs_of_pos (by positivity : (0:ℝ) < 10^19)]
    exact mul_le_of_le_one_right (by positivity) (chebEval_abs_le_one k hx.1 hx.2)

theorem poly_exact (hp : k+p.length ≤ n) (x : ℝ) :
    interp n (polynomial k p) x = polynomial k p x := by
  induction p generalizing k with
  | nil => simp [Hol.weights,polynomial]
  | cons a p ih =>
    rw [List.length_cons] at hp
    have he := ih (k:=k+1) (by omega)
    have ht := exact_low (n:=n) (m:=k) (by omega) x
    rw [Hol.weights] at ht he ⊢
    simp only [polynomial,mul_add,Finset.sum_add_distrib]
    rw [he,← ht,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

end
end VortexM2.PanelTrace
