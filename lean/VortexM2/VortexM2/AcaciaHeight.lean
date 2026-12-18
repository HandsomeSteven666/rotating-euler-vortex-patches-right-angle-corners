import VortexM2.AcaciaSites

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

open Density (mass)
open Hemlock (sum_bound)

def delta (w : ℕ) := Wall.add [2^102] (row w)
def weight (p : Pair) := mass (delta p.r) + mass (delta p.i)
def tilt (w : ℕ) := Wall.add [5*2^100] (row w)
def mix (l : ℤ) (u v : ℕ) := Wall.add (delta u) (Wall.mul l (delta v))
def joint (l : ℤ) (p q : Pair) :=
  mass (mix (-2) p.r q.r) + mass (mix l p.i q.i)
def light (m : ℕ) :=
  decide (100*weight (here m) ≤ 19*2^102) &&
  decide (100*weight (half m) ≤ 17*2^102) &&
  decide (weight (top m) ≤ 2^101) &&
  decide (mass (tilt (top m).r) ≤ 2^100) &&
  decide (100*joint 2 (half m) (here m) ≤ 21*2^102) &&
  decide (100*joint (-2) (half m) (here m) ≤ 21*2^102)

theorem light_all (hm : m ∈ Icc 2 3) : light m = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> decide +kernel

theorem delta_eq (w : ℕ) (y : ℝ) :
    (terms 0 (delta w)).eval y = (terms 0 (row w)).eval y+2^102 := by
  unfold delta
  cases row w <;> simp [Wall.add,terms,Polynomial.Chebyshev.T_zero] <;> ring

theorem offset (w : ℕ) (hy : y ∈ Icc (-1:ℝ) 1) :
    |atY w y+1| ≤ (mass (delta w):ℝ)/2^102 := by
  have he : (terms 0 (delta w)).eval y = (terms 0 (row w)).eval y+2^102 := by
    unfold delta
    cases row w <;> simp [Wall.add,terms,Polynomial.Chebyshev.T_zero] <;> ring
  have hh := sum_bound hy (delta w) 0
  rw [he] at hh
  rw [atY,Calyx.value,abs_le]
  rw [abs_le] at hh
  constructor <;> linarith only [hh.1,hh.2]


theorem norm_delta (v : Pair) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖v.val y-Aspen.linear 1‖ ≤ (weight v:ℝ)/2^102 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  norm_num [Complex.sub_re,Complex.sub_im,Aspen.linear,Pair.val]
  exact (add_le_add (offset _ hy) (offset _ hy)).trans (by rw [weight,Int.cast_add,add_div];norm_num)

theorem add_eval (p q : Poly) (i : ℕ) (y : ℝ) :
    (terms i (Wall.add p q)).eval y = (terms i p).eval y+(terms i q).eval y := by
  induction p generalizing i q with
  | nil => simp [Wall.add,terms]
  | cons a p ih =>
    cases q with
    | nil => simp [Wall.add,terms]
    | cons b q => simp only [Wall.add,terms,Polynomial.eval_add,Polynomial.eval_mul,
        Polynomial.eval_C,Int.cast_add,ih];ring

theorem mul_eval (l : ℤ) (p : Poly) (i : ℕ) (y : ℝ) :
    (terms i (Wall.mul l p)).eval y = (l:ℝ)*(terms i p).eval y := by
  unfold Wall.mul
  induction p generalizing i with
  | nil => simp [terms]
  | cons a p ih => simp only [List.map_cons,terms,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Int.cast_mul,ih];ring

theorem mix_bound (l : ℤ) (u v : ℕ) (hy : y ∈ Icc (-1:ℝ) 1) :
    |(atY u y+1)+l*(atY v y+1)| ≤ (mass (mix l u v):ℝ)/2^102 := by
  have h := sum_bound hy (mix l u v) 0
  rw [mix,add_eval,mul_eval,delta_eq,delta_eq] at h
  rw [mix,atY,atY,Calyx.value,Calyx.value,abs_le]
  rw [abs_le] at h
  constructor <;> linarith only [h.1,h.2]

def high (m : ℕ) (y : ℝ) := (top m).val y
def low (m : ℕ) (y : ℝ) := (half m).val y
def turn (m : ℕ) (p : Bool) (y : ℝ) := -Maple.pick p ((here m).val y)

theorem shifted_bound (hm : m ∈ Icc 2 3) (hy : y ∈ Icc (-1:ℝ) 1) (p : Bool) :
    ‖low m y+2*turn m p y-2*Fir.target p‖ ≤ 21/100 := by
  have hc := light_all hm
  simp only [light,joint,Bool.and_eq_true,decide_eq_true_eq] at hc
  let l : ℤ := if p then -2 else 2
  have h : 100*((mass (mix (-2) (half m).r (here m).r):ℝ)+mass (mix l (half m).i (here m).i)) ≤
      21*2^102 := by
    cases p
    · exact_mod_cast hc.1.2
    exact_mod_cast hc.2
  have hb := (add_le_add (mix_bound (-2) (half m).r (here m).r hy)
    (mix_bound l (half m).i (here m).i hy)).trans (by linarith only [h] : _ ≤ (21:ℝ)/100)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  cases p <;> norm_num [turn,low,l,Maple.pick,Complex.sub_re,Complex.sub_im,Fir.target,
    Fir.origin,Aspen.linear,Pair.val,Complex.div_ofNat_re,Complex.div_ofNat_im] at hb ⊢ <;>
    ring_nf at hb ⊢ <;> exact hb

end
end VortexM2.Acacia
