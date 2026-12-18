import VortexM2.AcaciaSlices
import VortexM2.CatalpaFace

open Filter Set
namespace VortexM2.Acacia
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Ginkgo (Rows Tile entry)
open Sequoia (pack pack_ok factor)

def edgeTest (k : ℤ) (p q : Rows) := Block.test field 145 (2^126)
  (Block.plus field ((pack true p).scale k) ((pack false q).scale (-(2^120))))

def plain (k : ℤ) (p q : Ginkgo.Pair) := edgeTest k p.r q.r && edgeTest k p.i q.i

def aligned (j : ℕ) (p q : Tile) := plain (factor j) p.d q.d && plain (2^120) p.h q.h

variable {k₀ : ℤ} {v₁ v₂ : Rows} {p₀ p₁ : Ginkgo.Pair}

theorem test_ok (hc : edgeTest k₀ v₁ v₂ = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    |(k₀:ℝ)/2^120*entry v₁ 1 y-entry v₂ (-1) y| ≤ 1/2^81 := by
  have h := ((pack_ok v₁ true).scale k₀).plus ((pack_ok v₂ false).scale (-(2^120)))
  have hh := h.bound hc hy
  simp only [if_true,Bool.false_eq_true,if_false] at hh
  push_cast at hh
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh.1,hh.2]

theorem plain_ok (hc : plain k₀ p₀ p₁ = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖(((k₀:ℝ)/2^120:ℝ):ℂ)*p₀.val 1 y-p₁.val (-1) y‖ ≤ 1/2^80 := by
  rw [plain,Bool.and_eq_true] at hc
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  exact (add_le_add (test_ok hc.1 hy) (test_ok hc.2 hy)).trans (by norm_num)

theorem same (hc : plain (2^120) p₀ p₁ = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖p₀.val 1 y-p₁.val (-1) y‖ ≤ 1/2^80 := by
  have h := plain_ok hc hy
  norm_num at h ⊢
  exact h

theorem changed {u v : Ginkgo.Pair} (hz : ‖u.val 1 y‖ ≤ 4)
    (hc : plain Rowan.pivot u v = true) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖u.val 1 y-v.val (-1) y/Real.exp 2‖ ≤ 1/2^79 := by
  have hr : ‖(Rowan.anchor:ℂ)*u.val 1 y-v.val (-1) y‖ ≤ 1/2^80 := plain_ok hc hy
  have hx : (Real.exp 2:ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos 2).ne'
  rw [sub_div' hx,mul_comm (u.val 1 y),norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _)]
  have hh : 2 ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2:ℝ)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add le_rfl hr).trans ?_)
  rw [← sub_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  linarith only [mul_le_mul Rowan.anchor_close hz (norm_nonneg _) (by norm_num),hh]

end
end VortexM2.Acacia
