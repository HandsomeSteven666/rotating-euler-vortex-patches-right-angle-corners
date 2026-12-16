import VortexM2.ExchangeBracket

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

open Dozen (Id hat step coord)

def slot (j : Id) (d : ℝ) := 12*coord d ∈ Icc (j.val:ℝ) (j.val+1:ℝ)
def prior (j : Id) : Id := ⟨j.val-1,by have := j.isLt;omega⟩

variable {i j : Id}

theorem slot_exists (hd : 0 < d) : ∃ j, slot j d := by
  have hs : 0 ≤ 12*coord d := by unfold coord;positivity
  have ht : 12*coord d < 12 := by
    have hh : coord d < 1 := (div_lt_one (by positivity : 0 < d+1/4)).mpr (by linarith)
    linarith only [hh]
  refine ⟨⟨⌊12*coord d⌋₊,(Nat.floor_lt hs).mpr (by push_cast;exact ht)⟩,
    Nat.floor_le hs,(Nat.lt_floor_add_one _).le⟩

theorem step_low (h : slot j d) (hi : k < j.val) : step d k = 1 := by
  have hl : (k:ℝ)+1 ≤ j.val := by exact_mod_cast hi
  rw [step,min_eq_left (le_max_of_le_right (by linarith only [hl,h.1]))]

theorem step_high (h : slot j d) (hi : j.val < k) : step d k = 0 := by
  have hl : (j.val:ℝ)+1 ≤ k := by exact_mod_cast hi
  rw [step,max_eq_left (by linarith only [hl,h.2]),min_eq_right zero_le_one]

theorem step_self (h : slot j d) : step d j = 12*coord d-j.val := by
  rw [step,max_eq_right (sub_nonneg.mpr h.1),min_eq_right (by linarith only [h.2])]

theorem step_at (h : slot j d) (i : Id) :
    hat i d = (if i = j then 12*coord d-j.val else 0) +
      (if i = prior j then if j.val = 0 then 0 else 1-(12*coord d-j.val) else 0) := by
  unfold hat
  simp only [Fin.ext_iff,prior]
  rcases lt_trichotomy i.val j.val with hl|hl|hl
  · rw [if_neg hl.ne,zero_add,step_low h hl]
    rcases (show i.val+1 ≤ j.val from hl).eq_or_lt with hv|hv
    · rw [if_pos (by omega),if_neg (by omega),hv,step_self h]
    rw [if_neg (by omega),step_low h hv,sub_self]
  · rw [if_pos hl,hl,step_self h,step_high h (by omega),sub_zero]
    by_cases hj : j.val = 0
    · simp [hj]
    rw [if_neg (by omega),add_zero]
  rw [if_neg hl.ne',if_neg (by omega),step_high h hl,step_high h (by omega),sub_zero,add_zero]

end
end VortexM2.Exchange
