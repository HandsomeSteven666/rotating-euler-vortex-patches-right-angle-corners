import VortexM2.CedarRows

open Set hiding prod
namespace VortexM2.Cedar
noncomputable section
open Sector
open Wall (Poly add mul)
open Density (mass prod)
open Mask (pack)
open Frond (delay bump Circle)
open Sap (terms)
open scoped ComplexConjugate
variable {w k n m i j a b r s u v D E : ℕ} {p q : Poly}
variable {x y : ℝ} {Z W X Y : ℂ}

def cells (p : List ℕ) : Grid := p.map (Graded.unpack 57)

def val (p : List ℕ) (x y : ℝ) := (sheet 0 (cells p) y).eval x/2^92

def data (w : ℕ) (p : List ℕ) := load 208 w 56 36 false 0 (cells p)

def square (w : ℕ) (p q r : List ℕ) :=
  let a := data w p
  let b := data w q
  Block.plus 208 w (Block.plus 208 w (a.times a) (b.times b)) ((data w r).scale (-(2^94)))

def check (p q r : List ℕ) :=
  decide (p.length ≤ 37) && decide (q.length ≤ 37) && decide (r.length ≤ 37) &&
    test 208 225 33525 (2^96) (square 225 p q r)

variable {p₀ q₀ r₀ : List ℕ}

theorem data_ok (hp : p₀.length ≤ 37) (w : ℕ) :
    Exact 208 w (data w p₀) (fun x y => 2^94*val p₀ x y) := by
  have hs : shape 56 (cells p₀) := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact Frond.length _ _
  have hv : 0+(cells p₀).length ≤ 36+1 := by simpa [cells] using hp
  apply (load_ok (by decide : 0 < 208) hs hv false w).congr
  intro x y
  rw [val,select,if_neg (by decide)]
  ring

theorem square_ok (hp : p₀.length ≤ 37) (hq : q₀.length ≤ 37) (hr : r₀.length ≤ 37)
    (w : ℕ) : Exact 208 w (square w p₀ q₀ r₀)
      (fun x y => 2^188*(val p₀ x y^2+val q₀ x y^2-val r₀ x y)) := by
  have ha := data_ok hp w
  have hb := data_ok hq w
  apply (((ha.times ha).plus (hb.times hb)).plus ((data_ok hr w).scale (-(2^94)))).congr
  intro x y
  push_cast
  ring

theorem checked (ht : check p₀ q₀ r₀ = true) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    |val p₀ x y^2+val q₀ x y^2-val r₀ x y| ≤ 1/2^76 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hh := (square_ok ht.1.1.1 ht.1.1.2 ht.1.2 _).bound ht.2 hx hy
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2^188)] at hh
  push_cast at hh
  linarith only [hh]

end
end VortexM2.Cedar
