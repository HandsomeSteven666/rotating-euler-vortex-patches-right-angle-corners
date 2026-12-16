import VortexM2.ExchangeHats

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

open Dozen (hat coord)

def adjacent (j : Dozen.Id) (d : ℝ) (v : Dozen.Id → ℝ) :=
  (12*coord d-j.val)*v j +
    (if j.val = 0 then 0 else 1-(12*coord d-j.val))*v (prior j)

theorem sum_adjacent {j : Dozen.Id} (h : slot j d) (v : Dozen.Id → ℝ) :
    ∑ i, hat i d * v i = adjacent j d v := by
  simp only [step_at h,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib]
  by_cases he : j.val = 0
  · simp [he,adjacent]
  simp [he,adjacent]

def pair (I : Dozen.Id → Bracket) (j : Dozen.Id) (d : ℝ) : Bracket :=
  ⟨fun s => adjacent j d (fun i => (I i).lo s),
   fun s => adjacent j d (fun i => (I i).hi s)⟩

theorem blend_pair (I : Dozen.Id → Bracket) {j : Dozen.Id} (h : slot j d) :
    blend I d = pair I j d := by
  unfold blend pair
  exact congrArg₂ Bracket.mk (funext fun _ => sum_adjacent h _) (funext fun _ => sum_adjacent h _)

end
end VortexM2.Exchange
