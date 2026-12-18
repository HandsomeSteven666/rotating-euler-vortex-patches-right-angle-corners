import VortexM2.HazelPair

open Set hiding prod
namespace VortexM2.Hazel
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

theorem edge_ok (i : ℕ) (p : Poly) (x y : ℝ) :
    Alder.value i (p.map (fun z => [z])) x y = (terms i p).eval y := by
  induction p generalizing i with
  | nil => simp [Alder.value,sheet,terms]
  | cons z p ih =>
    rw [List.map_cons,Alder.sum,ih]
    simp [Alder.τ,terms]

variable {h₀ : Input} {q₀ : Poly}

theorem height (hh : Alder.test h₀ q₀ = true) : h₀.data.length ≤ 36+1 := by
  simp only [Alder.test,Bool.and_eq_true,decide_eq_true_eq] at hh
  simpa [Input.data] using hh.1.1.1

theorem input_ok (hh : Alder.test h₀ q₀ = true) :
    Exact bits width (input h₀) (fun x y => 2^112*h₀.atPoint x y) := by
  apply (Pine.grid_ok (by decide : 0 < bits) (Alder.shape_ok h₀) (height hh) false width).congr
  intro x y
  rw [Input.atPoint,Alder.value,select,if_neg (by decide)]
  ring

theorem offset_ok (hh : Alder.test h₀ q₀ = true) :
    Exact bits width (offset h₀) (fun _ y => 2^112*h₀.atPoint (-1) y) := by
  let v := (Willow.edge false h₀.data).map (fun z => [z])
  have hs : shape 0 v := by
    intro p hp
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hp
    simp
  have hv : v.length ≤ 36+1 := by simpa [v,Willow.edge] using height hh
  apply (Pine.grid_ok (by decide : 0 < bits) hs hv false width).congr
  intro x y
  rw [select,if_neg (by decide),← Alder.value,edge_ok,Willow.edge_eq,if_neg (by decide),
    Input.atPoint]
  ring

theorem vector_ok (hm : m ∈ Icc 2 3) : Rep (vector m) 112 (Alder.vector m) :=
  ⟨input_ok (Alder.tests hm).2.1,input_ok (Alder.tests hm).2.2⟩

theorem slope_ok (hm : m ∈ Icc 2 3) : Rep (slope m) 112 (Willow.factor m) := by
  constructor
  · apply (input_ok (Alder.tests hm).1).congr
    intro x y
    simp [Willow.factor]
  apply (Cedar.scalar_ok bits width (2^112)).congr
  intro x y
  norm_num [Willow.factor]

theorem fixed_ok (hm : m ∈ Icc 2 3) (p : Bool) :
    Rep (fixed m p) 112 (fun _ y => Willow.shiftAt m p y) := by
  constructor
  · apply ((offset_ok (Alder.tests hm).2.1).scale (-1)).congr
    intro x y
    cases p <;> simp [Willow.shiftAt,Maple.pick,Alder.vector]
  apply ((offset_ok (Alder.tests hm).2.2).scale (if p then -1 else 1)).congr
  intro x y
  cases p <;> simp [Willow.shiftAt,Maple.pick,Alder.vector]

set_option maxRecDepth 4096 in
theorem shorten : Graded.unpack 24 Willow.digits = Frond.lift Willow.digits := by decide +kernel

theorem growth_ok :
    Exact bits width growth (fun x _ => 2^121*Stem.poly Willow.digits x) := by
  apply (Cedar.along_x bits width (a:=23) (Frond.length 24 Willow.digits)).congr
  intro x y
  rw [shorten,Stem.poly]
  ring

end
end VortexM2.Hazel
