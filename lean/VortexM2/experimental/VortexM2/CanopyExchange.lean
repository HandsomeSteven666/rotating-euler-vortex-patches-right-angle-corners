import VortexM2.CanopyAligned
import VortexM2.CanopyPoint

open Set MeasureTheory Filter
namespace VortexM2.Canopy
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}
variable {X Y Z U V W B : ℂ}
open Bridge
variable {T D : ℂ} {p q : ℝ}

open RootGrid

theorem linear_value (a h : ℝ) (w : ℕ → ℝ) (G : ℕ → ℝ → ℝ) (n : ℕ) :
    Moments.value (fun x => ∑ j ∈ Finset.range n, w j*G j x) a h =
      ∑ j ∈ Finset.range n, w j*Moments.value (G j) a h := by
  simp only [Moments.value,FarQuad.rule,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem linear_eval (g : Grid a b) (w : ℕ → ℝ) (G : ℕ → ℝ → ℝ) (n : ℕ) :
    g.eval (fun x => ∑ j ∈ Finset.range n, w j*G j x) =
      ∑ j ∈ Finset.range n, w j*g.eval (G j) := by
  simp only [Grid.eval,linear_value,Finset.mul_sum]
  rw [Finset.sum_comm]

def stencil (F : ℝ → ℝ) := first.eval F + second.eval F

theorem exchange (G : ℝ → ℝ → ℝ) (n : ℕ) (r : ℝ) :
    stencil (fun x => interp n (G x) r) = interp n (fun t => stencil (fun x => G x t)) r := by
  let w := fun j => Hol.basis n j r
  let g := fun j x => G x (node n j)
  simp only [Hol.weights,stencil]
  rw [linear_eval first w g n,linear_eval second w g n,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => (mul_add _ _ _).symm

theorem left_site (hx : x ∈ Icc (pad 1) (low 1)) : Site x := by
  have hp := pad_pos zero_lt_one
  have hu : x ≤ 1-pad 1 := hx.2
  refine ⟨⟨hp.trans_le hx.1,by linarith only [hu,hp]⟩,hx.1,?_⟩
  exact le_trans (by linarith only [hu]) (neg_le_abs _)

theorem right_site (hx : x ∈ Icc (1+pad 1) 96) : Site x := by
  have hp := pad_pos zero_lt_one
  exact ⟨⟨by linarith only [hx.1,hp],hx.2⟩,by linarith only [hx.1],
    le_trans (by linarith only [hx.1]) (le_abs_self _)⟩

theorem stencil_change {G : ℝ → ℝ} (he : 0 ≤ e)
    (hb : ∀ x, Site x → |F x-G x| ≤ e) : |stencil F-stencil G| ≤ 96*e := by
  have h1 := first.change (F:=F) (G:=G) (fun _ x hx => hb x (left_site hx))
  have h2 := second.change (F:=F) (G:=G) (fun _ x hx => hb x (right_site hx))
  rw [stencil,stencil,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num [low,pad]) he

end
end VortexM2.Canopy
