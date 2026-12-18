import VortexM2.LigustrumBridge

open Set hiding prod
namespace VortexM2.Ligustrum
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

open Ginkgo (Pair Tile digits weight nonzero velocity smooth tail)
open Myrica (masks panels approx)
theorem exchange_rate (j n : ℕ) (p : Pair) : Rep ((rate n p).scale 32) 96
    (fun x y => (weight j:ℂ)*Ginkgo.velocity j p x y) := by
  apply (rate32_ok n p).congr
  intro x y
  simp only [Ginkgo.velocity,← mul_assoc,mul_div_cancel₀ _ (nonzero n),mul_div_cancel₀ _ (nonzero j)]

theorem realOnly_ok (j : ℕ) (p : Cassis.Input) (l : ℕ) :
    Rep (realOnly j p l) 112 (fun x y => (Linden.scalar p l x y:ℂ)) := by
  refine ⟨one_ok j p l,?_⟩
  apply (Cedar.scalar_ok (bits j) (width j) 0).congr
  intro x y
  simp

theorem offset_ok (j w : ℕ) :
    Exact (bits j) (width j) (offset j w) (fun _ y => 2^111*Myrica.atY w y) := by
  rw [offset,Ginkgo.column_eq _ _ (show (Myrica.row w).length ≤ 49+1 from Frond.length 50 w)]
  apply (Cedar.along_y (bits j) (width j) (a:=49) (Frond.length 50 w)).congr
  intro x y
  rw [Myrica.atY,Calyx.value,Myrica.row]
  ring

theorem fixed_ok (m j : ℕ) (p : Bool) :
    Rep (fixed m j p) 111 (fun _ y => Myrica.turn m p y) := by
  constructor
  · apply ((offset_ok j _).scale (-1)).congr
    intro x y
    cases p <;> simp [Myrica.turn,Maple.pick,Myrica.base]
  apply ((offset_ok j _).scale (if p then -1 else 1)).congr
  intro x y
  cases p <;> simp [Myrica.turn,Maple.pick,Myrica.base]

theorem xp_ok (j : ℕ) : Exact (bits (idx j)) (width (idx j)) (xp j)
    (fun x _ => 2^121*(Laurel.Xval j x).re) := by
  by_cases hj : j = 7
  · simp only [xp,Laurel.Xval,if_pos hj]
    apply (Cedar.scalar_ok _ _ _).congr
    intro x y
    norm_num
  simp only [xp,Laurel.Xval,if_neg hj,Complex.ofReal_re]
  apply (Cedar.along_x _ _ (show (digits j).length ≤ (digits j).length-1+1 by omega)).congr
  intro x y
  rw [Laurel.estimate,Stem.poly,digits]
  ring

theorem vpart_ok (m j : ℕ) : Rep (vpart m j) 233
    (fun x y => Laurel.Xval j x*(approx m j x y).v) := by
  have h := (input_ok (idx j) (panels m j).v (masks m j).v).real
    (h₀:=fun x => (Laurel.Xval j x).re) (b:=121) (xp_ok j)
  apply h.congr
  intro x y
  unfold Laurel.Xval
  split <;> simp [approx,Linden.state]

theorem basis_ok (m j : ℕ) (p : Bool) : Rep (basis m j p) 233
    (fun x y => Laurel.Yval j x*Myrica.turn m p y) := by
  by_cases hj : j = 7
  · have hh : Exact (bits (idx j)) (width (idx j))
        (Cedar.horizontal (Frond.cheb (bits (idx j)) ((digits j).length-1) (digits j)))
        (fun x _ => 2^121*Laurel.estimate j x) := by
      apply (Cedar.along_x _ _ (show (digits j).length ≤ (digits j).length-1+1 by omega)).congr
      intro x y
      rw [Laurel.estimate,Stem.poly,digits]
      ring
    simp only [basis,yp,Laurel.Yval,if_pos hj]
    exact ((fixed_ok m (idx j) p).real hh).raise 1
  simp only [basis,yp,Laurel.Yval,if_neg hj,one_mul]
  exact ((fixed_ok m (idx j) p).raise 121).raise 1

theorem base_ok (m j : ℕ) :
    Rep (base m j) 112 (fun x y => 2+(approx m j x y).u) :=
  (two_ok _).plus (input_ok _ (panels m j).u (masks m j).u)

theorem origin_ok (m j : ℕ) (p : Bool) :
    Rep (origin m j p) 222 (fun x y => 2+(approx m j x y).u-
      (Myrica.theta m y:ℂ)*Myrica.turn m p y) := by
  have hc := offset_ok (idx j) (Myrica.column m).e
  have h : Rep ((fixed m (idx j) p).real (angle m (idx j))) 222
      (fun x y => (Myrica.theta m y:ℂ)*Myrica.turn m p y) := by
    constructor
    · apply (hc.times (fixed_ok m (idx j) p).re).congr
      intro x y
      rw [Complex.re_ofReal_mul,Myrica.theta]
      ring
    apply (hc.times (fixed_ok m (idx j) p).im).congr
    intro x y
    rw [Complex.im_ofReal_mul,Myrica.theta]
    ring
  exact ((base_ok m j).raise 110).sub h

theorem middle_ok (m j : ℕ) (p : Bool) (a : Tile) :
    Rep (middle m j p a) 329 (fun x y =>
      smooth (approx m j x y) (Laurel.Xval j x) (Laurel.Yval j x)
        (Myrica.theta m y) (Myrica.turn m p y) (a.d.val x y) (a.h.val x y)) := by
  have h := (vpart_ok m j).scale 3
  rw [Int.cast_ofNat] at h
  exact (((origin_ok m j p).raise 107).plus
    ((h.plus (basis_ok m j p)).times (packed_ok _ a.d))).sub
      (((vpart_ok m j).plus (basis_ok m j p)).times (packed_ok _ a.h))

theorem lower_ok (m j : ℕ) (p : Bool) (z a : Tile) :
    Rep (lower m j p z a) 329 (fun x y => (Ginkgo.weight j:ℂ)*
      tail (approx m j x y) (Laurel.Xval j x) (Laurel.Yval j x) (Myrica.turn m p y)
        (a.d.val x y) (z.h.val x y) (Ginkgo.velocity j z.h x y)) := by
  let d := idx j
  have h := ((base_ok m j).raise 217).plus
    (((vpart_ok m j).plus (basis_ok m j p)).times (packed_ok d a.d))
  have hh := (((packed_ok d z.h).scale (Ginkgo.weight j)).plus (exchange_rate j d z.h)).raise 112
  have e := ((realOnly_ok d (panels m j).e (masks m j).e).rot.times (packed_ok d z.h)).scale (Ginkgo.weight j)
  apply ((h.scale (Ginkgo.weight j)).sub ((hh.plus e).raise 121)).congr
  intro x y
  simp only [tail,approx,Linden.state]
  ring

end
end VortexM2.Ligustrum
