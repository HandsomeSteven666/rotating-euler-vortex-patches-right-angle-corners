import VortexM2.ReedPair

open Set hiding prod
namespace VortexM2.Reed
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

open Alder (Input)
variable {h₀ : Input} {q₀ : Poly}

theorem offset_ok (hh : Alder.test h₀ q₀ = true) :
    Exact bits width (offset h₀) (fun _ y => 2^112*h₀.atPoint (-1) y) := by
  let v := (Willow.edge false h₀.data).map (fun z => [z])
  have hs : shape 0 v := by
    intro p hp
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hp
    simp
  have hv : v.length ≤ 36+1 := by simpa [v,Willow.edge] using Hazel.height hh
  apply (Pine.grid_ok (by decide : 0 < bits) hs hv false width).congr
  intro x y
  rw [select,if_neg (by decide),← Alder.value,Hazel.edge_ok,Willow.edge_eq,if_neg (by decide),
    Input.atPoint]
  ring

theorem fixed_ok (hm : m ∈ Icc 2 3) (p : Bool) :
    Rep (fixed m p) 112 (fun _ y => Willow.shiftAt m p y) := by
  constructor
  · apply ((offset_ok (Alder.tests hm).2.1).scale (-1)).congr
    intro x y
    cases p <;> simp [Willow.shiftAt,Maple.pick,Alder.vector]
  apply ((offset_ok (Alder.tests hm).2.2).scale (if p then -1 else 1)).congr
  intro x y
  cases p <;> simp [Willow.shiftAt,Maple.pick,Alder.vector]

theorem input_ok {l : Flax.Input} {z : Flax.Range} (hh : Flax.test z l q₀ = true) :
    Exact bits width (input l) (fun x y => 2^112*l.atPoint x y) := by
  simp only [Flax.test,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hv : l.data.length ≤ 36+1 := by simpa [Flax.Input.data] using hh.1.1.1
  apply (Pine.grid_ok (by decide : 0 < bits) (Flax.shape_ok l) hv false width).congr
  intro x y
  rw [Flax.Input.atPoint,Alder.value,select,if_neg (by decide)]
  ring

theorem vector_ok (hm : m ∈ Icc 2 3) (hj : j < 4) : Rep (vector m j) 112 (Flax.vector m j) := by
  constructor
  · apply ((input_ok (Flax.checked hm hj).1).scale (-1)).congr
    intro x y
    simp [Flax.vector,Aspen.linear]
  apply (Cedar.scalar_ok bits width (-(2^112))).congr
  intro x y
  norm_num [Flax.vector,Aspen.linear]

theorem slope_ok (hm : m ∈ Icc 2 3) (hj : j < 4) : Rep (slope m j) 112 (Flax.factor m j) := by
  constructor
  · apply (input_ok (Flax.checked hm hj).2).congr
    intro x y
    simp [Flax.factor]
  apply (Cedar.scalar_ok bits width (2^112)).congr
  intro x y
  norm_num [Flax.factor]

theorem growth_ok (hj : j < 4) :
    Exact bits width (growth j) (fun x _ => 2^121*Stem.poly (Flax.band j).digits x) := by
  apply (Cedar.along_x bits width (a:=48) (Frond.length 49 (Flax.band j).digits)).congr
  intro x y
  rw [(Flax.verified hj).2.2,Stem.poly]
  ring

end
end VortexM2.Reed
