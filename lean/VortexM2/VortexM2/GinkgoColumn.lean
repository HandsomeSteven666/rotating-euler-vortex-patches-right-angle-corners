import VortexM2.MyrtleModels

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

open Pine (flat line slow leaf tree merge)
def takeScalar (p : Poly) := Cedar.scalar (p.headD 0)
def column (k a : ℕ) (p : Poly) :=
  let h := line k a 0 (tree k takeScalar 5 (p.map fun x => [x]))
  Frond.Block.mk a h.word h.cost

theorem column_aux (k a : ℕ) (p : Poly) (hl : i+p.length ≤ a+1) :
    line k a i (flat k takeScalar (p.map fun x => [x])) = slow k a i p := by
  induction p generalizing i with
  | nil => simp [line,flat,Pine.empty,slow,Frond.key,mass]
  | cons v p ih =>
    rw [List.length_cons] at hl
    have ht := ih (i:=i+1) (by omega)
    have hw := congrArg Block.word ht
    have hc := congrArg Block.cost ht
    simp only [line,slow] at hw hc
    have hv : i+1+(flat k takeScalar (p.map fun x => [x])).len ≤ a+1 := by
      rw [Pine.flat_len,List.length_map]
      omega
    rw [List.map_cons,flat]
    simp only [line,slow,Frond.key,mass]
    congr 1
    · rw [Pine.align_word k a i _ _ hv,hw]
      simp [takeScalar,Cedar.scalar]
      ring
    simp only [merge,leaf,takeScalar,List.headD_cons,Cedar.scalar,mul_add]
    rw [hc]

theorem column_eq (k a : ℕ) (hp : p.length ≤ a+1) : column k a p = Frond.cheb k a p := by
  unfold column
  rw [Pine.tree_eq,column_aux k a p (by omega)]
  rfl

end
end VortexM2.Ginkgo
