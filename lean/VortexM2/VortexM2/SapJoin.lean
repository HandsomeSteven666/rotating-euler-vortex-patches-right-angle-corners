import VortexM2.SapModels

open Set MeasureTheory Filter
namespace VortexM2.Sap
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

/-- Both endpoints are integers before multiplication by the common
scale factor for this mode. -/
def ends : List ℤ → ℤ × ℤ
  | [] => (0,0)
  | v::p => let u := ends p; (v-u.1,v+u.2)

def row (w : ℕ) := Graded.unpack 65 w

def joins (v : ℤ) : List ℕ → Bool
  | [] => true
  | w::p =>
    let h := ends (row w)
    decide (h.1 = v) && joins h.2 p

def valid (p : List ℕ) : Bool := decide (p.length = 10) && joins 0 p

def check (p : List (List ℕ)) : Bool := decide (p.length = 19) && p.all valid

theorem take_valid {p : List (List ℕ)} (hc : check p = true) (hn : n < 19) :
    valid (p.getD n []) = true := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  have hi : n < p.length := by rw [hc.1];exact hn
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact hc.2 _ (List.getElem_mem hi)

theorem joins_zero {p : List ℕ} {v : ℤ} (hj : joins v p = true) (hl : 0 < p.length) :
    (ends (row (p.getD 0 0))).1 = v := by
  cases p with
  | nil => simp at hl
  | cons w p =>
    rw [joins,Bool.and_eq_true,decide_eq_true_eq] at hj
    exact hj.1

theorem joins_next {p : List ℕ} {v : ℤ} (hj : joins v p = true) (hl : i+1 < p.length) :
    (ends (row (p.getD (i+1) 0))).1 = (ends (row (p.getD i 0))).2 := by
  induction i generalizing p v with
  | zero =>
    cases p with
    | nil => simp at hl
    | cons w p =>
      rw [joins,Bool.and_eq_true] at hj
      exact joins_zero hj.2 (by simpa using hl)
  | succ i ih =>
    cases p with
    | nil => simp at hl
    | cons w p =>
      rw [joins,Bool.and_eq_true] at hj
      exact ih hj.2 (by simpa using hl)

end
end VortexM2.Sap
