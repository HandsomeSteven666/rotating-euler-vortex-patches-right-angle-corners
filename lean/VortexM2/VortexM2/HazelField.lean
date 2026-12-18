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

def entry (p : Rows) (x y : ℝ) := Alder.value 0 (unpack p) x y/2^102
def gradient (p : Rows) (x y : ℝ) := 2*Alder.dx 0 (unpack p) x y/2^102

def Pair.val (p : Pair) (x y : ℝ) : ℂ := ⟨entry p.r x y,entry p.i x y⟩
def Pair.grad (p : Pair) (x y : ℝ) : ℂ := ⟨gradient p.r x y,gradient p.i x y⟩

def sized (p : Rows) := decide (p.length ≤ 33) && decide ((cell false p).cost ≤ 2^105) &&
    decide ((cell true p).cost ≤ 2^106)
def valid (p : Pair) := sized p.r && sized p.i

variable {v₁ : Rows} {c₁ : Pair}

theorem rows_ok (hs : sized v₁ = true) :
    shape 39 (unpack v₁) ∧ (unpack v₁).length ≤ 32+1 := by
  simp only [sized,Bool.and_eq_true,decide_eq_true_eq] at hs
  refine ⟨?_,by simpa [unpack] using hs.1.1⟩
  intro r hr
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hr
  exact Frond.length _ _

theorem entry_ok (hs : sized v₁ = true) :
    Exact bits width (cell false v₁) (fun x y => 2^104*entry v₁ x y) := by
  obtain ⟨ha,hb⟩ := rows_ok hs
  apply (Pine.grid_ok (by decide : 0 < bits) ha hb false width).congr
  intro x y
  rw [select,if_neg (by decide),entry,Alder.value]
  ring

theorem gradient_ok (hs : sized v₁ = true) :
    Exact bits width ((cell true v₁).scale 2) (fun x y => 2^104*gradient v₁ x y) := by
  obtain ⟨ha,hb⟩ := rows_ok hs
  apply ((Pine.grid_ok (by decide : 0 < bits) ha hb true width).scale 2).congr
  intro x y
  rw [select,if_pos rfl,gradient,Alder.dx]
  push_cast
  ring

theorem packed_ok (hs : valid c₁ = true) : Rep (packed c₁) 104 c₁.val := by
  rw [valid,Bool.and_eq_true] at hs
  exact ⟨entry_ok hs.1,entry_ok hs.2⟩

theorem rate_ok (hs : valid c₁ = true) : Rep (rate c₁) 104 c₁.grad := by
  rw [valid,Bool.and_eq_true] at hs
  exact ⟨gradient_ok hs.1,gradient_ok hs.2⟩

def coord (t : ℝ) := 2*t-1

theorem derive (v : Rows) (t y : ℝ) :
    HasDerivAt (fun s => entry v (coord s) y) (gradient v (coord t) y) t := by
  have hd : HasDerivAt coord 2 t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul 2).sub_const 1)
  have h := (Alder.path hd (hasDerivAt_const t y) 0 (unpack v)).div_const (2^102)
  simpa only [entry,gradient,zero_mul,add_zero] using h

theorem Pair.derive (p : Pair) (t y : ℝ) :
    HasDerivAt (fun s => p.val (coord s) y) (p.grad (coord t) y) t := by
  have h := (Hazel.derive p.r t y).ofReal_comp.add
    ((Hazel.derive p.i t y).ofReal_comp.mul_const Complex.I)
  convert h using 1
  · funext x
    apply Complex.ext <;> simp [Pair.val]
  · apply Complex.ext <;> simp [Pair.grad]

end
end VortexM2.Hazel
