import VortexM2.RatInterval
import Mathlib.Data.Rat.Floor

namespace VortexM2.RatInterval

def snap (bits : ℕ) (a : RatInterval) : RatInterval :=
  let d : ℚ := 2^bits
  ⟨(⌊a.lo*d⌋:ℚ)/d,(⌈a.hi*d⌉:ℚ)/d⟩

theorem encloses_snap {a : RatInterval} {x : ℝ} (h : a.Encloses x) (bits : ℕ) :
    (a.snap bits).Encloses x := by
  let d : ℚ := 2^bits
  have hd : 0<d := by unfold d; positivity
  have hl : (⌊a.lo*d⌋:ℚ)/d≤a.lo := (div_le_iff₀ hd).2 (Int.floor_le _)
  have hu : a.hi≤(⌈a.hi*d⌉:ℚ)/d := (le_div_iff₀ hd).2 (Int.le_ceil _)
  exact ⟨(by exact_mod_cast hl : ((a.snap bits).lo:ℝ)≤(a.lo:ℝ)).trans h.1,
    h.2.trans (by exact_mod_cast hu : (a.hi:ℝ)≤((a.snap bits).hi:ℝ))⟩

def mulGrid (bits : ℕ) (a b : RatInterval) : RatInterval := (a.mul b).snap bits
def addGrid (bits : ℕ) (a b : RatInterval) : RatInterval := (a.add b).snap bits
def subGrid (bits : ℕ) (a b : RatInterval) : RatInterval := (a.sub b).snap bits
def divGrid (bits : ℕ) (a b : RatInterval) : RatInterval := (a.div b).snap bits

theorem encloses_mulGrid {a b : RatInterval} {x y : ℝ} (hx : a.Encloses x) (hy : b.Encloses y) (bits : ℕ) :
    (mulGrid bits a b).Encloses (x*y) := encloses_snap (encloses_mul hx hy) bits

theorem encloses_addGrid {a b : RatInterval} {x y : ℝ} (hx : a.Encloses x) (hy : b.Encloses y) (bits : ℕ) :
    (addGrid bits a b).Encloses (x+y) := encloses_snap (encloses_add hx hy) bits

theorem encloses_subGrid {a b : RatInterval} {x y : ℝ} (hx : a.Encloses x) (hy : b.Encloses y) (bits : ℕ) :
    (subGrid bits a b).Encloses (x-y) := encloses_snap (encloses_sub hx hy) bits

theorem encloses_divGrid {a b : RatInterval} {x y : ℝ} (hp : 0<b.lo)
    (hx : a.Encloses x) (hy : b.Encloses y) (bits : ℕ) :
    (divGrid bits a b).Encloses (x/y) := encloses_snap (encloses_div hp hx hy) bits

def sumGrid (bits : ℕ) (a : ℕ → RatInterval) : ℕ → RatInterval
  | 0 => point 0
  | n+1 => addGrid bits (sumGrid bits a n) (a n)

theorem encloses_sumGrid {a : ℕ → RatInterval} {f : ℕ → ℝ} (bits n : ℕ)
    (h : ∀ k<n,(a k).Encloses (f k)) :
    (sumGrid bits a n).Encloses ((Finset.range n).sum f) := by
  induction n with
  | zero => simpa only [sumGrid,Finset.range_zero,Finset.sum_empty,Rat.cast_zero] using encloses_point 0
  | succ n ih =>
    rw [sumGrid,Finset.sum_range_succ]
    exact encloses_addGrid (ih (fun k hk => h k (by omega))) (h n (by omega)) bits

#print axioms encloses_sumGrid
end VortexM2.RatInterval
