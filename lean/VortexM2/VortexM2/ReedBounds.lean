import VortexM2.ReedField

open Set hiding prod
namespace VortexM2.Reed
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

variable {M : ℕ} {h : Block} {f : Cedar.Surface} {v₁ : Rows} {c₁ : Pair}

theorem cost (hs : Exact bits width h f) (hw : 2*h.dx < width)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    |f x y| ≤ (h.cost:ℝ) := by
  obtain ⟨p,_,hm,_,hv⟩ := hs hw
  obtain ⟨z,hz⟩ := Frond.circle hx
  obtain ⟨u,hu⟩ := Frond.circle hy
  have he := Cedar.bound 0 width p hz.norm hu.norm
  rw [hv x y z u hz hu,norm_mul,norm_mul,norm_pow,norm_pow,hz.norm,hu.norm,one_pow,one_pow,
    one_mul,one_mul,Complex.norm_real,Real.norm_eq_abs] at he
  exact he.trans (by exact_mod_cast hm)

theorem size (hs : sized M v₁ = true) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    |entry v₁ x y| ≤ M ∧ |gradient v₁ x y| ≤ 8 := by
  have hv := cost (entry_ok hs) (by change 2*51 < width;decide) hx hy
  have hu := cost (gradient_ok hs) (by change 2*51 < width;decide) hx hy
  simp only [sized,Bool.and_eq_true,decide_eq_true_eq] at hs
  have ha : ((cell false v₁).cost:ℝ) ≤ M*2^96 := by exact_mod_cast hs.1.2
  have hb : ((cell true v₁).cost:ℝ) ≤ 2^98 := by exact_mod_cast hs.2
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2^96)] at hv hu
  rw [Block.scale] at hu
  norm_num only [Int.natAbs_ofNat,Int.cast_mul,Int.cast_natCast,Nat.cast_ofNat] at hu
  exact ⟨by linarith only [hv,ha],by linarith only [hu,hb]⟩

theorem norm (hs : valid M c₁ = true) (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖c₁.val x y‖ ≤ 2*M ∧ ‖c₁.grad x y‖ ≤ 16 := by
  rw [valid,Bool.and_eq_true] at hs
  have hl := size hs.1 hx hy
  have hr := size hs.2 hx hy
  exact ⟨(Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add hl.1 hr.1).trans (by rw [two_mul])),
    (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add hl.2 hr.2).trans (by norm_num))⟩

end
end VortexM2.Reed
