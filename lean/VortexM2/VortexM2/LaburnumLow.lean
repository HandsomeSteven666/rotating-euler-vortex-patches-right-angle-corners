import VortexM2.LaburnumTrack

open Filter Set
namespace VortexM2.Laburnum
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

open Frond (Pair Represents time)
open Petal (sub bounded mul sub_ok mul_ok)
open Cassis (Vector)
open Prunus (unit startCode twoCode threeCode)
variable {q q₁ q₂ : Pair} {f g : ℝ → ℂ} {w v : Vector}

def magnitude (v : Vector) := (Petal.code v.r).cost+(Petal.code v.i).cost
def low (m : ℕ) := (List.range 17).all fun n => decide (magnitude (tableAt m 8 n) ≤ 2^102)

set_option exponentiation.threshold 16384
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem low2 : low 2 = true := by decide +kernel
theorem low3 : low 3 = true := by decide +kernel

theorem low_bound (hm : m ∈ Icc 2 3) (hn : n ≤ 16) (hx : x ∈ Icc (-1:ℝ) 1) :
    ‖liftP (tableAt m 8 n) x‖ ≤ 2 := by
  have h : low m = true := by obtain ⟨_,_⟩ := hm;interval_cases m; exact low2;exact low3
  simp only [low,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  have hu := h n (by omega)
  let p : Vector → Pair := fun v => ⟨Petal.code v.r,Petal.code v.i⟩
  have hb (w : ℕ) : Exact field (Petal.code w) (fun x => 2^101*atX w x) := by
    apply (Petal.code_ok _).congr
    intro y
    unfold Petal.poly atX
    ring
  have hv (v : Vector) : Represents (p v) (2^101) (liftP v) := ⟨hb _,hb _⟩
  have hh := Petal.max_norm (hv (tableAt m 8 n)) (by positivity) hx
  change (2:ℝ)^101*‖liftP (tableAt m 8 n) x‖ ≤ (magnitude (tableAt m 8 n):ℝ) at hh
  linarith only [hh,show (magnitude (tableAt m 8 n):ℝ) ≤ 2^102 by exact_mod_cast hu]
theorem discard (hp : Profile m F M) (hd : Cotinus.window d) (h : range 8 d start) :
    |primitive m F d 8 start| ≤ 3/10^15 := by
  let b (n : ℕ) := (start:ℂ)*liftP (tableAt m 8 n) (position 8 (Sorbus.time d start))
  have hx := Frond.position_mem h
  have he : Cotinus.Within b (fun _ => 0) (start/512) := by
    intro n hn
    simp only [b,sub_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (show 0 < start by norm_num [Lime.start])]
    refine (mul_le_mul_of_nonneg_left (low_bound hp.order hn hx)
      (by norm_num [Lime.start] : 0 ≤ start)).trans ?_
    have hh := one_le_pow₀ (n:=n) (show (1:ℝ) ≤ 14 by norm_num)
    unfold Lime.start
    linarith only [hh]
  have hh := Cotinus.mix_error hp hd he (by norm_num [Lime.start])
  have hz : Cotinus.mix (d/m) (Maple.vector m F d) (fun _ => 0) = 0 := by
    simp [Cotinus.mix,Cotinus.term,Cotinus.weight]
  rw [hz,sub_zero] at hh
  exact (Complex.abs_re_le_norm _).trans (hh.trans (by norm_num [Lime.start]))

end
end VortexM2.Laburnum
