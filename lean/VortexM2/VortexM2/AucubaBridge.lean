import VortexM2.AucubaPair

open Set hiding prod
namespace VortexM2.Aucuba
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

namespace Compact

open Ginkgo (Pair Tile Rows entry gradient depth unpack fits weight nonzero nPart mPart)
open Tamarix (masks panels approx)
theorem positive (j : ℕ) : 0 < bits j := by unfold bits;decide

theorem matrix_ok (j : ℕ) (d : Bool) (p : Grid) :
    Exact (bits j) (width j) (matrix j d p) (fun x y => 4*(select d (sheet 0 p y)).eval x) :=
  Pine.grid_ok (positive j) (fits p) (by omega : p.length ≤ p.length-1+1) d _

theorem entry_ok (j : ℕ) (p : Rows) :
    Exact (bits j) (width j) (cell j false p) (fun x y => 2^96*entry p x y) := by
  apply (matrix_ok j false (unpack p)).congr
  intro x y
  rw [select,if_neg (by decide),entry,Alder.value]
  ring

theorem gradient_ok (j : ℕ) (p : Rows) :
    Exact (bits j) (width j) (cell j true p) (fun x y => 2^95*gradient p x y) := by
  apply (matrix_ok j true (unpack p)).congr
  intro x y
  rw [select,if_pos rfl,gradient,Alder.dx]
  ring

theorem packed_ok (j : ℕ) (p : Pair) : Rep (packed j p) 96 p.val :=
  ⟨entry_ok j p.r,entry_ok j p.i⟩
theorem rate_ok (j : ℕ) (p : Pair) : Rep (rate j p) 95 p.grad :=
  ⟨gradient_ok j p.r,gradient_ok j p.i⟩

theorem rate32_ok (j : ℕ) (p : Pair) :
    Rep ((rate j p).scale 32) 96 (fun x y => (weight j:ℂ)*Ginkgo.velocity j p x y) := by
  constructor
  · apply ((rate_ok j p).re.scale 32).congr
    intro x y
    rw [Ginkgo.velocity,← mul_assoc (weight j:ℂ),mul_div_cancel₀ _ (nonzero j)]
    norm_num [Complex.mul_re]
    ring
  apply ((rate_ok j p).im.scale 32).congr
  intro x y
  rw [Ginkgo.velocity,← mul_assoc (weight j:ℂ),mul_div_cancel₀ _ (nonzero j)]
  norm_num [Complex.mul_im]
  ring

theorem delta_ok (j n : ℕ) (p : Pair) :
    Rep (((rate n p).scale 32).sub ((packed n p).scale (if j = 7 then weight j else 0)))
      96 (fun x y => (weight j:ℂ)*Laurel.diff j (p.val x y) (Ginkgo.velocity j p x y)) := by
  have hh := rate32_ok n p
  apply (hh.sub ((packed_ok n p).scale (if j = 7 then weight j else 0))).congr
  intro x y
  simp only [Laurel.diff,Ginkgo.velocity,← mul_assoc (weight n:ℂ),mul_div_cancel₀ _ (nonzero n)]
  split <;> simp only [mul_sub,← mul_assoc (weight j:ℂ),mul_div_cancel₀ _ (nonzero j),
    Int.cast_zero,zero_mul,sub_zero]

theorem one_ok (j : ℕ) (p : Cassis.Input) (l : ℕ) : Exact (bits j) (width j) (one j p l)
    (fun x y => 2^112*Linden.scalar p l x y) := by
  apply (matrix_ok j false (Linden.rows p l)).congr
  intro x y
  rw [Linden.scalar,Alder.value,select,if_neg (by decide)]
  ring

theorem input_ok (j : ℕ) (p : Cassis.Pair) (l : Linden.Width) :
    Rep (input j p l) 112 (Linden.pair p l) :=
  ⟨one_ok j p.r l.r,one_ok j p.i l.i⟩

theorem linkN_ok (m j : ℕ) (z a : Tile) :
    Rep (linkN m j z a) 208 (fun x y =>
      nPart (approx m j x y) (z.d.val x y)-a.d.val x y) :=
  ((input_ok 8 (panels m j).g (masks m j).g).times (packed_ok 8 z.d)).sub
    ((packed_ok 8 a.d).raise 112)

theorem linkM_ok (m j : ℕ) (z a : Tile) :
    Rep (linkM m j z a) 208 (fun x y =>
      (Ginkgo.weight j:ℂ)*(mPart (approx m j x y) (z.d.val x y)
        (Laurel.diff j (z.d.val x y) (Ginkgo.velocity j z.d x y))-a.h.val x y)) := by
  have hh := ((input_ok 8 (panels m j).u (masks m j).u).rot.times (packed_ok 8 z.d)).sub
    ((packed_ok 8 a.h).raise 112)
  have hv := (input_ok 8 (panels m j).v (masks m j).v).times (delta_ok j 8 z.d)
  apply (hv.plus (hh.scale (Ginkgo.weight j))).congr
  intro x y
  simp only [approx,Linden.state,mPart]
  ring

end Compact

end
end VortexM2.Aucuba
