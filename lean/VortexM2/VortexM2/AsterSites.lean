import VortexM2.AsterVectors

open Filter Set
namespace VortexM2.Aster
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

open Acacia (Pair row atY test narrow)
open Sage (Near b₀)
open Myrica (panels masks)
open Linden (rows)
variable {w l : ℕ} {k₀ : ℤ}

def input (z : ℤ) (p : Cassis.Input) (l w : ℕ) :=
  decide ((rows p l).length ≤ 72) && test z 1 (rows p l) (row w)

def chart (m j : ℕ) (z : ℤ) (q : Pair) :=
  let p := (panels m j).v
  let l := (masks m j).v
  input z p.r l.r q.r && input z p.i l.i q.i

def here (m : ℕ) := if m = 2 then here2 else here3
def half (m : ℕ) := if m = 2 then half2 else half3
def top (m : ℕ) := if m = 2 then top2 else top3
def shiftTest (m : ℕ) :=
  chart m 4 Sage.scale (here m) && chart m 4 b₀ (half m) && chart m 6 Sage.scale (top m)

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem passed (hm : m ∈ Icc 2 3) : shiftTest m = true := by
  obtain ⟨_,_⟩ := hm
  interval_cases m <;> decide +kernel

theorem component_ok {u : Cassis.Input} (hn : Near x k₀) (hc : input k₀ u l w = true)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    |Linden.scalar u l x y-atY w y| ≤ 1/2^84 := by
  simp only [input,Bool.and_eq_true,decide_eq_true_eq] at hc
  have h := narrow (by decide : (0:ℤ) ≤ 1) hn hc.1 hc.2 hy
  rw [Int.cast_one,one_mul] at h
  exact h

theorem vector {q : Pair} (hp : Profile m F M) (hj : j < 7)
    (hn : Near x k₀) (hy : y ∈ Icc (-1:ℝ) 1) (hc : chart m j k₀ q = true) :
    ‖Maple.vector m F (Myrica.site y*Laurel.point j x)-q.val y‖ ≤ 1/2^74 := by
  simp only [chart,Bool.and_eq_true] at hc
  have hg := Myrica.field_ok hp hj hn.real hy (Myrica.models hp.order hj hn.real hy)
  have he : ‖Maple.vector m F (Myrica.site y*Laurel.point j x)-(Myrica.approx m j x y).v‖ ≤
      1/2^75 := hg.v.gap
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add he
    (Complex.norm_le_abs_re_add_abs_im _)).trans ?_)
  rw [Complex.sub_re,Complex.sub_im]
  exact (add_le_add le_rfl (add_le_add (component_ok hn hc.1 hy)
    (component_ok hn hc.2 hy))).trans (by norm_num)

theorem unity : Near 1 Sage.scale := by
  constructor <;> norm_num [Sage.point,Sage.scale]

theorem mid_eq : Laurel.point 4 1 = 1 := by
  norm_num [Laurel.point,Laurel.band,Flax.step,Flax.tau]

theorem at_log (j : ℕ) (ha : 0 < a) :
    Laurel.point j (Flax.coord (Laurel.band j) (Real.log a)) = a := by
  rw [Laurel.point,Flax.step,Ginkgo.inverse,Real.exp_log ha]

theorem mid_ok (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖Maple.vector m F (Myrica.site y)-(here m).val y‖ ≤ 1/2^74 := by
  have hc := passed hp.order
  simp only [shiftTest,Bool.and_eq_true] at hc
  have h := vector hp (by decide : 4 < 7) unity hy hc.1.1
  rw [mid_eq,mul_one] at h
  exact h

theorem half_ok (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖Maple.vector m F (Myrica.site y*(1/2))-(half m).val y‖ ≤ 1/2^74 := by
  have hc := passed hp.order
  simp only [shiftTest,Bool.and_eq_true] at hc
  have h := vector hp (by decide : 4 < 7) Spruce.right hy hc.1.2
  rw [at_log 4 (by norm_num : (0:ℝ) < 1/2)] at h
  exact h

theorem top_ok (hp : Profile m F M) (hy : y ∈ Icc (-1:ℝ) 1) :
    ‖Maple.vector m F (Myrica.site y*Real.exp 2)-(top m).val y‖ ≤ 1/2^74 := by
  have hc := passed hp.order
  simp only [shiftTest,Bool.and_eq_true] at hc
  have h := vector hp (by decide : 6 < 7) unity hy hc.2
  rw [show Laurel.point 6 1 = Real.exp 2 by norm_num [Laurel.point,Laurel.band,Flax.step,Flax.tau]] at h
  exact h

end
end VortexM2.Aster
