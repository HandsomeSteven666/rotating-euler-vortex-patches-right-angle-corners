import VortexM2.DozenData
import VortexM2.ExactPolynomial

open Set MeasureTheory
namespace VortexM2.Gram
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}

open QPoly

def coefs (i : Dozen.Id) : P := List.map (fun z : ℤ => (z:ℚ)) (Dozen.data.getD i.val [])

def base (i : Dozen.Id) : P :=
  QPoly.comp (weightedFrom (coefs i) [1] [-1,2]) [0,65/64]

def gram (i : Dozen.Id) : P :=
  scale (4*(15/16)^3/1024^2) (0::0::QPoly.mul (base i) (base i))

def area (p : P) : ℚ := ∑ j ∈ Finset.range p.length, p.getD j 0 / ((j:ℚ)+1)

theorem coefs_length (i : Dozen.Id) : (coefs i).length = 8 := by
  unfold coefs
  rw [List.length_map]
  apply Dozen.layout.2
  have hi : i.val < Dozen.data.length := by rw [Dozen.layout.1]; exact i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem coeff (i : Dozen.Id) (n : ℕ) :
    ((coefs i).getD n 0 : ℝ) = ((Dozen.data.getD i []).getD n 0 : ℝ) := by
  simp only [coefs,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases (Dozen.data[i.val]?.getD [])[n]? <;> simp

theorem base_eval (i : Dozen.Id) (x : ℝ) :
    eval (base i) x = Dozen.poly i ((65/32)*x-1) := by
  have hw := weightedFrom_cheb (coefs i) 0
  rw [base,eval_comp,show weightedFrom (coefs i) [1] [-1,2] = weightedCheb 0 (coefs i) from hw,
    eval_weightedCheb,coefs_length,Dozen.poly]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff,Nat.zero_add]
  congr 2
  norm_num [eval]
  ring

theorem gram_eval (i : Dozen.Id) (x : ℝ) :
    eval (gram i) x = 4*(15/16)^3*x^2*(Dozen.poly i ((65/32)*x-1)/1024)^2 := by
  rw [gram,eval_scale,eval,eval,eval_mul,base_eval]
  push_cast
  ring

end
end VortexM2.Gram
