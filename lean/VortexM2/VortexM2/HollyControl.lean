import VortexM2.HollyNorms

open Filter Set
namespace VortexM2.Holly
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

open Willow (Close)
variable {q : Factors}

structure Control (E V S : ℂ) (m : ℕ) (q : Factors) (t : ℝ) : Prop where
  e : ‖E-q.e.val t‖ ≤ 1/2^88
  v : ‖V-(q.v m).val t‖ ≤ 1/2^76
  u : ‖E*V-q.u.val t‖ ≤ 1/2^83
  g : ‖(1+E*V)*S-q.g.val t‖ ≤ 1/2^74
  sq : ‖V*V-q.sq.val t‖ ≤ 1/2^70
  vg : ‖V*((1+E*V)*S)-q.vg.val t‖ ≤ 1/2^70
  vu : ‖V*(E*V)-q.vu.val t‖ ≤ 1/2^72
  size : ‖V‖ ≤ 4

theorem move {w : Field} (ht : t ∈ Icc (32:ℝ) 128)
    (hc : Close Z (w.eval (reduced t)) a b) (hw : w.test = true)
    (hh : b+1/2^89 ≤ c) : ‖Z-w.val t‖ ≤ c := by
  have he := drift hw ht
  rw [norm_sub_rev] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hc.gap he).trans hh)

def Works (m : ℕ) (F : ℝ → ℝ) (t : ℝ) :=
  Control (angle m t) (Maple.vector m F (Grove.angle t)) (slope m t) m (data m) t

theorem apply_control (hp : Profile m F M) (ht : t ∈ Icc (32:ℝ) 128) (hc : valid m q = true) :
    Control (angle m t) (Maple.vector m F (Grove.angle t)) (slope m t) m q t := by
  simp only [valid,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h₀,hr⟩,hl⟩,hw⟩ := hc
  have hv := hl
  simp only [limit,Bool.and_eq_true] at hv
  have v := vector_ok hp ht h₀ hv.1.1.1.1.1
  have e := angle_ok hp ht h₀
  have g := slope_ok hp ht h₀
  have h := norms v e g hr hl (inside ht)
  refine ⟨?_,?_,move ht h.u hw.1.1.1.1 (by norm_num),move ht h.g hw.1.1.1.2 (by norm_num),
    move ht h.sq hw.1.1.2 (by norm_num),move ht h.vg hw.1.2 (by norm_num),
    move ht h.vu hw.2 (by norm_num),v.exact⟩
  · rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact scale_ok hp ht h₀
  exact (fit hp ht).motion

theorem control (hp : Profile m F M) (ht : t ∈ Icc (32:ℝ) 128) : Works m F t :=
  apply_control hp ht (verified hp.order)

end
end VortexM2.Holly
