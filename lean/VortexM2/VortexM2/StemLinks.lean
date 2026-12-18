import VortexM2.StemMotion
import VortexM2.StemInitial

open Filter Set
namespace VortexM2.Stem
noncomputable section
open Sector
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

def boundary (m j i : ℕ) : ℂ :=
  ⟨(target (realInit m j) (re m j) i:ℝ)/2^120,
    (target (imagInit m j) (im m j) i:ℝ)/2^120⟩

theorem from_left (hm : m ∈ Icc 2 3) (hi : i < 10) (hj : j < m) :
    ‖vector m j i (knot i)-boundary m j i‖ ≤ 1/2^116 := by
  have h := verified hm hi hj
  simp only [pass,Bool.and_eq_true] at h
  have he := (details h.1.1.1 (x:=0) (by constructor <;> norm_num)).1
  have hf := (details h.1.1.2 (x:=0) (by constructor <;> norm_num)).1
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,vector,boundary,left]
  exact (add_le_add he hf).trans (by norm_num)

theorem previous (m j i : ℕ) : boundary m j (i+1) = vector m j i (knot (i+1)) := by
  simp [boundary,vector,target,right]

theorem vector_correct (hm : m ∈ Icc 2 3) (hi : i < 10) (hj : j < m)
    (ht : t ∈ Icc (knot i) (knot (i+1))) :
    ‖vector m j i t-trueValue m j t‖ ≤ ((i:ℝ)+1)/2^89 := by
  refine (move hm hi hj ht).trans ?_
  induction i generalizing t with
  | zero =>
    have he := from_left hm hi hj
    change ‖vector m j 0 (knot 0) - seed m j‖ ≤ 1/2^116 at he
    have hs := start_correct hm hj
    refine (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add he hs)) le_rfl).trans ?_
    norm_num
  | succ i ih =>
    have hu : i < 10 := by omega
    have hv : knot (i+1) ∈ Icc (knot i) (knot (i+1)) :=
      ⟨Sap.knot_mono.monotone (by omega),le_rfl⟩
    have he := from_left hm hi hj
    rw [previous] at he
    have hh := (move hm hu hj hv).trans (ih hu hv)
    have hh' := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add he hh)
    rw [Nat.cast_succ]
    linarith only [hh']

theorem near_low (hm : m ∈ Icc 2 3) (hi : i < 10) (hj : j < m)
    (ht : t ∈ Icc (knot i) (knot (i+1))) :
    ‖vector m j i t-Frond.center (Frond.data m i) j (position i t)‖ ≤ 1/2^77 := by
  have h := verified hm hi hj
  simp only [pass,Bool.and_eq_true] at h
  have hx := Frond.position_mem ht
  have he := (details h.1.1.1 hx).2.2
  have hf := (details h.1.1.2 hx).2.2
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  exact (add_le_add he hf).trans (by norm_num)

theorem rotation (hm : m ∈ Icc 2 3) (hi : i < 10) (hj : j < m)
    (ht : t ∈ Icc (knot i) (knot (i+1))) :
    ‖(Frond.turn m j t)^2-Frond.center (Frond.data m i) j (position i t)‖ ≤ 1/2^70 := by
  have hs : t ∈ Icc (0:ℝ) 128 := by
    have hl := (Sap.knot_mono.monotone (Nat.zero_le i)).trans ht.1
    have hr := ht.2.trans (Sap.knot_mono.monotone (show i+1 ≤ 10 by omega))
    norm_num [knot] at hl hr
    exact ⟨hl,hr⟩
  have he := vector_correct hm hi hj ht
  rw [norm_sub_rev] at he
  have hh := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add he (near_low hm hi hj ht))
  have hp : (i:ℝ) < 10 := by exact_mod_cast hi
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (true_change hm hs j) hh).trans (by linarith only [hp]))

end
end VortexM2.Stem
