import VortexM2.WorkedBounds

open Set
namespace VortexM2.Contact
def readRow (base : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,a,t => (a,t%base)
  | i+1,_,t => readRow base i (right (t%base)) (t/base)

theorem read_mem (b : ℕ) {i n a t : ℕ} (h : i < n) :
    Member b n a t (readRow b i a t).1 (readRow b i a t).2 := by
  induction i generalizing a t n with
  | zero =>
    cases n with
    | zero => omega
    | succ => exact .head
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n => exact .tail (ih (by omega))

end VortexM2.Contact

namespace VortexM2.Cell.Worked
open Contact Source
noncomputable section

def idx := 25333381059054080000000000
def row := 25654877433767540000000000000524727000081712

theorem archived : Record (mesh 8) idx row := by
  have he : readRow (radix Fold8.scale) 27 Fold8.p20.a Fold8.p20.data = (idx,row) := by decide +kernel
  have h := read_mem (radix Fold8.scale) (i := 27) (n := Fold8.p20.count)
    (a := Fold8.p20.a) (t := Fold8.p20.data) (by decide)
  rw [he] at h
  refine ⟨⟨Fold8.p20,?_,h⟩,by decide,by decide,by decide⟩
  change Fold8.p20 ∈ Fold8.chunks
  exact List.getElem_mem (l := Fold8.chunks) (show 20 < Fold8.chunks.length by decide)

theorem endpoints : left (mesh 8) idx = a ∧ last (mesh 8) row = c ∧
    lower row = 524727 ∧ upper row = 81712 := by
  have he : (mesh 8).scale = 10^25 := by decide
  have hr : right row = 25654877433767540000000000 := by decide
  refine ⟨?_,?_,by decide,by decide⟩
  · norm_num [left,he,idx,a,x]
  · rw [last,he,hr,min_eq_right]
    · norm_num [c,y]
    · norm_num
      linarith [Real.pi_gt_three]

/-- Check the signed upper margin using only the printed decimal endpoints.
The decimal quotient does not justify the extra digits in the worked example. -/
def printed := (69576693/10^8 - 68900857/10^8 - pad c)/(4*Real.pi*c^2)
theorem rounding :
    81712/10^9 < printed ∧ printed < 81712383121/10^15 := by
  have hc : 0 < c := by norm_num [c,y]
  have hp : 0 < 4*Real.pi*c^2 := by positivity
  rw [printed,lt_div_iff₀ hp,div_lt_iff₀ hp]
  norm_num [pad,c,y]
  constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]

theorem upper_budget : need c 81712 ≤ 69576693/10^8 - 68900857/10^8 := by
  have hc : 0 < c := by norm_num [c,y]
  have h := (lt_div_iff₀ (by positivity : 0 < 4*Real.pi*c^2)).mp
    (show (81712:ℝ)/10^9 < (69576693/10^8 - 68900857/10^8 - pad c)/(4*Real.pi*c^2)
      from rounding.1)
  unfold need
  push_cast
  linarith

theorem lower_budget : need a 524727 ≤ 4231851/10^8 := by
  norm_num [need,pad,a,x]
  linarith [Real.pi_lt_d6]

def fL := joint 8 a (bot 8 c) (bot 8 a)
def fU := joint 8 c (top 8 a) (top 8 c)

/-- Remaining *physical integral* bounds. Bounds on fixed integrals are not
deduced from the decimal margins stored in the mesh. -/
structure Integrals : Prop where
  low : 4231851/10^8 ≤
    block (8/5) (bot 8) fL - ribbon (8/5) (bot 8) (top 8) fL
  high : block (8/5) (top 8) fU ≤ -(69576693/10^8)
  negative : ribbon (8/5) (bot 8) (top 8) fU ≤ 68900857/10^8

theorem exported (e : Integrals) :
    Mixed 8 (left (mesh 8) idx) (last (mesh 8) row) (lower row) (upper row) := by
  obtain ⟨ha,hc,hl,hu⟩ := endpoints
  rw [ha,hc,hl,hu]
  refine ⟨lower_budget.trans e.low,upper_budget.trans ?_⟩
  change _ ≤ -block (8/5) (top 8) fU - ribbon (8/5) (bot 8) (top 8) fU
  linarith only [e.high,e.negative]

theorem contact (e : Integrals) : ∀ d ∈ Icc a c, Signs 8 d := by
  have h := exported e
  rw [endpoints.1,endpoints.2.1] at h
  exact fun _ hd => mixed (by decide) (by linarith [domain.1.1]) domain.2.1.2 domain.2.2.2
    archived.lo archived.hi h hd

#print axioms archived
#print axioms rounding
#print axioms contact
end
end VortexM2.Cell.Worked
