import VortexM2.PolarSite

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}
variable {A X : ℤ}
open Bridge (R rp)
open Primitive (logAnti plane)
variable {q h w : ℝ} {P U Q H V : ℤ}
open LogFit (Block count input)
open PlaneFit (site)
variable {i : Fin 32} {j : ℕ} {c e : List ℕ} {b₀ : Block}

def center (e : List ℕ) (j : ℕ) := (FastQ.midpoint e j:ℝ) / FastQ.unit

def height (c : List ℕ) (j : ℕ) (b : Block) (k : ℕ) (i : Fin 32) :=
  FastQ.q c (input j b k i)

def Near (c e : List ℕ) (j : ℕ) (b : Block) (k : ℕ) (i : Fin 32) :=
  PlaneFit.Box (center e j) (site b k i) (height c j b k i)

theorem column_error (h : Near c e j b₀ k i) :
    |plane (center e j) (site b₀ k i) (height c j b₀ k i) -
      decode (column c e j b₀ k i)| ≤ 1/2^145 := by
  have hp := FastQ.unit_pos
  unfold column
  dsimp only
  apply kernel_error h
  · unfold center
    push_cast
    rw [radix,Nat.cast_mul]
    field_simp
    ring
  · rw [Int.cast_mul,loc_real,Int.cast_natCast,radix,Nat.cast_mul]
    ring
  · rw [Int.cast_mul,loc_real,Int.cast_natCast,radix,Nat.cast_mul]
    unfold height FastQ.q sampleCode
    field_simp
    ring
  · unfold height FastQ.q sampleCode
    rw [mul_div_cancel₀ _ hp.ne']

theorem valid {F : ℝ → ℝ} {L : Wall.Poly} {α β : ℤ}
    (hq : PlaneFit.Accurate F (FastQ.q c))
    (ht : FastQ.passes c L α β e j = true)
    (hj : j < 176) (hk : k < count b₀) (i : Fin 32) : Near c e j b₀ k i := by
  rw [FastQ.passes,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hh := LogFit.param_mem hj
  have hz : (Fine.zi j:ℝ)/scale ∈ Ioc (0:ℝ) (1/80) := ⟨hh.1,hh.2.trans (by norm_num)⟩
  refine ⟨?_,PlaneFit.site_mem hk i,(hq _ (LogFit.sample_mem hj hk i)).1⟩
  rw [center,ht.1]
  exact (hq _ hz).1

end
end VortexM2.Polar
