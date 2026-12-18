import VortexM2.GinkgoResidual

open Set hiding prod
namespace VortexM2.Ginkgo
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Cedar (Grid Block row load Exact shape sheet select)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y t a₀ b₀ h l ε δ : ℝ} {v₀ : Grid} {Z W X Y : ℂ}

def enough (z : Code j) (m : ℤ) := decide (2*z.r.dx < width j) &&
  decide (2*z.i.dx < width j) && decide (z.r.cost+z.i.cost ≤ m*2^96)
def boundD (j : ℕ) : ℤ := if j < 5 then 4 else 1
def boundJ (j : ℕ) : ℤ := if j < 5 then 6 else 2
def sized (j : ℕ) (z : Tile) :=
  enough (packed j z.d) (boundD j) && enough (change j z.d) (weight j*boundJ j) &&
  enough (packed j z.h) 6 && enough ((rate j z.h).scale 32) (weight j*14)

theorem cost {h : Block} {f : Cedar.Surface} (hs : Exact (bits j) (width j) h f) (hw : 2*h.dx < width j)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    |f x y| ≤ (h.cost:ℝ) := by
  obtain ⟨p,_,hm,_,hv⟩ := hs hw
  obtain ⟨z,hz⟩ := Frond.circle hx
  obtain ⟨u,hu⟩ := Frond.circle hy
  have he := Cedar.bound 0 (width j) p hz.norm hu.norm
  rw [hv x y z u hz hu,norm_mul,norm_mul,norm_pow,norm_pow,hz.norm,hu.norm,one_pow,one_pow,
    one_mul,one_mul,Complex.norm_real,Real.norm_eq_abs] at he
  exact he.trans (by exact_mod_cast hm)

theorem norm {z : Code j} {f : ℝ → ℝ → ℂ} {M : ℤ}
    (hu : Rep z 96 f) (hc : enough z M = true) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) : ‖f x y‖ ≤ M := by
  simp only [enough,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hr := cost hu.re hc.1.1 hx hy
  have hi := cost hu.im hc.1.2 hx hy
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2^96)] at hr hi
  have ht : (z.r.cost:ℝ)+z.i.cost ≤ M*2^96 := by exact_mod_cast hc.2
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  linarith only [hr,hi,ht]

theorem sizes (j : ℕ) :
    (boundD j:ℝ) = (Laurel.region j).size ∧ (boundJ j:ℝ) = (Laurel.region j).rate := by
  unfold boundD boundJ Laurel.region
  split_ifs <;> norm_num [Laurel.Region.size,Laurel.Region.rate]

theorem unscale {m : ℤ} (h : ‖(weight j:ℂ)*Z‖ ≤ ((weight j*m:ℤ):ℝ)) :
    ‖Z‖ ≤ (m:ℝ) := by
  have ht : 0 < (weight j:ℝ) := Laurel.pos j
  rw [norm_mul,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos ht,Int.cast_mul] at h
  exact le_of_mul_le_mul_left h ht

end
end VortexM2.Ginkgo
