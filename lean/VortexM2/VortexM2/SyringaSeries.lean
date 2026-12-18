import VortexM2.CornusBranch

open Filter Set
namespace VortexM2.Syringa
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

variable {b₀ b₁ : ℕ → ℂ}

def line (e r : ℝ) (b : ℕ → ℂ) : ℕ → ℂ
  | 0 => 2*(r:ℂ)*b 1-(e:ℂ)*b 0
  | n+1 =>
    4*((e:ℂ)*b (n+1)/(↑(n+1:ℕ):ℂ)+(r:ℂ)*b (n+2)/(↑(n+2:ℕ):ℂ))/(↑(n+3:ℕ):ℂ)

def fold (Z : ℂ) (b : ℕ → ℂ) (j : ℕ) : ℕ → ℂ
  | 0 => 0
  | n+1 => b j + Z*fold Z b (j+1) n

def evaluate (n : ℕ) (e r x : ℝ) (U : ℂ) (b : ℕ → ℂ) :=
  (x:ℂ)*U^2*fold ((r:ℂ)*U) (line e r b) 0 (n+1)

theorem expansion (Z : ℂ) (b : ℕ → ℂ) (j n : ℕ) :
    fold Z b j n = ∑ k ∈ Finset.range n, Z^k*b (j+k) := by
  induction n generalizing j with
  | zero => simp [fold]
  | succ n ih =>
    rw [fold,ih,Finset.sum_range_succ',Finset.mul_sum,pow_zero,one_mul,add_comm]
    refine congrArg (·+b j) (Finset.sum_congr rfl ?_)
    intro k _
    rw [show j+1+k = j+(k+1) by omega,pow_succ',mul_assoc]

theorem split (n : ℕ) (e r x : ℝ) (U : ℂ) (b : ℕ → ℂ) :
    evaluate n e r x U b =
      (x:ℂ)*U^2*line e r b 0+
      ∑ j ∈ Finset.range n, (x:ℂ)*U^2*(((r:ℂ)*U)^(j+1)*line e r b (j+1)) := by
  rw [evaluate,expansion,Finset.sum_range_succ',add_comm,mul_add,Finset.mul_sum]
  simp only [Nat.zero_add,pow_zero,one_mul]

theorem fold_real (Z : ℂ) (e r : ℝ) (b : ℕ → ℂ) (j n : ℕ) :
    conj (fold (conj Z) (line e r b) j n) + fold Z (line e r b) j n =
      2*fold Z (line e r (fun k => ((b k).re:ℂ))) j n := by
  have h (W : ℂ) : conj W+W = 2*(W.re:ℂ) := by
    apply Complex.ext <;> simp
    ring
  have hl (i : ℕ) : conj (line e r b i)+line e r b i =
      2*line e r (fun k => ((b k).re:ℂ)) i := by
    cases i with
    | zero =>
      simp only [line,map_sub,map_mul,map_ofNat,Complex.conj_ofReal]
      rw [show (↑(b 0).re:ℂ) = (conj (b 0)+b 0)/2 by rw [h]; ring,
        show (↑(b 1).re:ℂ) = (conj (b 1)+b 1)/2 by rw [h]; ring]
      ring
    | succ i =>
      simp only [line,map_add,map_mul,map_ofNat,Complex.conj_ofReal,map_div₀,map_natCast]
      rw [show (↑(b (i+1)).re:ℂ) = (conj (b (i+1))+b (i+1))/2 by rw [h];ring,
        show (↑(b (i+2)).re:ℂ) = (conj (b (i+2))+b (i+2))/2 by rw [h];ring]
      ring
  induction n generalizing j with
  | zero => simp [fold]
  | succ n ih =>
    rw [fold,fold,fold,map_add,map_mul,starRingEnd_self_apply,add_add_add_comm,hl,← mul_add,ih]
    ring

theorem paired (n : ℕ) (e r x : ℝ) (U : ℂ) (b : ℕ → ℂ) (Z W : ℂ)
    (hz : 2*Z = evaluate n e r x (conj U) b) (hw : 2*W = evaluate n e r x U b) :
    (Z+W).re = (evaluate n e r x U (fun k => ((b k).re:ℂ))).re := by
  have h : conj Z+W = evaluate n e r x U (fun k => ((b k).re:ℂ)) := by
    apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
    rw [mul_add,← show conj (2*Z) = 2*conj Z by rw [map_mul,map_ofNat],hz,hw]
    unfold evaluate
    rw [map_mul,map_mul,Complex.conj_ofReal,map_pow,starRingEnd_self_apply,← mul_add,
      ← show conj ((r:ℂ)*U) = r*conj U by simp,fold_real]
    ring
  rw [← h,Complex.add_re,Complex.add_re,Complex.conj_re]

end
end VortexM2.Syringa
