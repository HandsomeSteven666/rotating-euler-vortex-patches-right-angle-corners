import VortexM2.MyricaBound

open Filter Set
namespace VortexM2.Myrica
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

open Willow (Close same)
open Laurel (State state)
variable {w q : State} {α β γ δ ε η μ : ℝ} {O O₀ E S V₀ T₀ X₀ Y₀ D H J K N P : ℂ}

open Laurel (Region leading trailing remainder)
open Ginkgo (Split first_eq second_eq append)

open Cassis (Near)
open Salix (chain)
structure Bound (q w : State) : Prop where
  e : Close q.e w.e (1/3) (1/2^76)
  v : Close q.v w.v 4 (1/2^75)
  u : Close q.u w.u 1 (1/2^76)
  g : Close q.g w.g 8 (1/2^73)


theorem curr (hf : Salix.ModelFit q w) {v : State} (hw : Near w v) : Bound q v :=
  ⟨chain hf.e hw.e (by norm_num) (by norm_num),chain hf.v hw.v (by norm_num) (by norm_num),
   chain hf.u hw.u (by norm_num) (by norm_num),chain hf.g hw.g (by norm_num) (by norm_num)⟩

theorem prev (hf : Cassis.ModelFit q w) {v : State} (hw : Near w v) : Bound q v :=
  ⟨chain hf.e hw.e (by norm_num) (by norm_num),chain hf.v hw.v (by norm_num) (by norm_num),
   chain hf.u hw.u (by norm_num) (by norm_num),chain hf.g hw.g (by norm_num) (by norm_num)⟩

theorem short (hf : ModelFit q w) {v : State} (hw : Near w v) : Bound q v :=
  ⟨chain hf.e hw.e (by norm_num) (by norm_num),chain hf.v hw.v (by norm_num) (by norm_num),
   chain hf.u hw.u (by norm_num) (by norm_num),chain hf.g hw.g (by norm_num) (by norm_num)⟩

structure Parameters (q w : State) (r : Region) (X X₀ Y Y₀ O O₀ T T₀ : ℂ) : Prop where
  field : Bound q w
  x : Close X X₀ r.factor (1/2^76)
  y : Close Y Y₀ 1 (1/2^76)
  angle : Close O O₀ (1/40) (1/2^76)
  t : Close T T₀ 3 (1/2^75)

variable {r : Region}

theorem front {E : ℂ} (hp : Parameters (state E V S) w r X X₀ Y Y₀ O O₀ T T₀)
    (hz : ‖Z‖ ≤ r.step) (hc : Split r w X₀ Y₀ O₀ T₀ D J H K N P) :
    ‖Z*leading (state E V S) X Y O T D J‖ ≤ 1/2^59 := by
  have h₂ := same (show ‖(2:ℂ)‖ ≤ 2 by norm_num)
  have h₃ := same (show ‖(3:ℂ)‖ ≤ 3 by norm_num)
  have hi := h₂.mul (same Complex.norm_I.le)
  have a := hp.x.mul hp.field.v
  have b := hp.y.mul hp.t
  have n := append (hp.field.g.mul (same hc.d)) hc.n
  have g := append ((hp.field.v.mul (same hc.j)).add
    ((hi.mul hp.field.u).mul (same hc.d))) hc.m
  have h := ((h₂.add hp.field.u).sub (hp.angle.mul hp.t)).add (((h₃.mul a).add b).mul n)
  have hh := (same hz).mul (h.sub ((a.add b).mul g))
  rw [first_eq]
  have he := mul_le_mul hz hc.f (norm_nonneg _) ((norm_nonneg _).trans hz)
  rw [← norm_mul] at he
  exact hh.pass he (by cases r <;> norm_num [Region.step,Region.factor,Region.size,
    Region.rate,Region.tol])

theorem back {E : ℂ} (hp : Parameters (state E V S) w r X X₀ Y Y₀ O O₀ T T₀)
    (hz : ‖Z‖ ≤ r.step) (hc : Split r w X₀ Y₀ O₀ T₀ D J H K N P) :
    ‖Z*remainder (state E V S) X Y T T₀ D H K‖ ≤ 1/2^52 := by
  have h₂ := same (show ‖(2:ℂ)‖ ≤ 2 by norm_num)
  have hi := h₂.mul (same Complex.norm_I.le)
  have h := append (hp.field.g.mul (same hc.d)) hc.n
  have b := ((hp.x.mul hp.field.v).add (hp.y.mul hp.t)).mul h
  have d := ((same hc.h).add (same hc.k)).add ((hi.mul hp.field.e).mul (same hc.h))
  have a := ((h₂.add hp.field.u).add b).sub d
  have hu : ‖trailing (state E V S) X Y T D H K‖ ≤ 1/2^61 := by
    rw [second_eq]
    exact a.pass hc.g (by cases r <;> norm_num [Region.size,Region.factor])
  rw [remainder,norm_mul]
  have h₁ := mul_le_mul hp.t.exact hu (norm_nonneg _) (by norm_num)
  have h₂' := mul_le_mul hp.t.gap (d.exact.trans (by norm_num : _ ≤ (24:ℝ)))
    (norm_nonneg _) (by norm_num)
  rw [← norm_mul] at h₁ h₂'
  have he := (norm_add_le _ _).trans (add_le_add h₁ h₂')
  exact (mul_le_mul hz he (norm_nonneg _) ((norm_nonneg _).trans hz)).trans
    (by cases r <;> norm_num [Region.step])

theorem transfer {E : ℂ} (hp : Parameters (state E V S) w r X X₀ Y Y₀ O O₀ T T₀)
    (hz : ‖Z‖ ≤ r.step) (hc : Split r w X₀ Y₀ O₀ T₀ D J H K N P) :
    ‖Z*leading (state E V S) X Y O T D J‖ ≤ 1/2^59 ∧
    ‖-Z*remainder (state E V S) X Y T T₀ D H K‖ ≤ 1/2^52 :=
  ⟨front hp hz hc,back hp (by rwa [norm_neg] : ‖-Z‖ ≤ r.step) hc⟩

end
end VortexM2.Myrica
