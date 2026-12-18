import VortexM2.ShortFitSamples
import VortexM2.ShortFitGuards

open Set MeasureTheory Filter
namespace VortexM2.ShortFit
noncomputable section
open Sector RootGrid

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F G : ℝ → ℝ} {A : Wall.Poly}
variable {p : List ℤ} {α : ℤ}

open Canopy (samples read compressed parameter)

theorem fit2 : Matches coeff2 code2 :=
  matches_of_guard guard2.2.1 guard2.2.2.1 guard2.2.2.2

theorem fit3 : Matches coeff3 code3 :=
  matches_of_guard guard3.2.1 guard3.2.2.1 guard3.2.2.2

def code (m : ℕ) := if m = 2 then code2 else code3
def formula (m : ℕ) := if m = 2 then coeff2 else coeff3

theorem fits (m : ℕ) : Matches (formula m) (code m) := by
  unfold formula code
  split
  · exact fit2
  exact fit3

theorem size23 (m : ℕ) : (formula m).length = 23 := by
  unfold formula
  split
  · exact guard2.2.1
  exact guard3.2.1

def Checked (m : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ j < 112, |samples F (node 112 j)-read (code m) j| ≤ 1/2^69

theorem propagated (hp : p.length ≤ 112) (hx : x ∈ Icc (-1:ℝ) 1)
    (h : ∀ j < 112, |F (node 112 j)-value p (node 112 j)| ≤ 3/2^69) :
    |interp 112 F x - value p x| ≤ 24/2^68 := by
  have he : interp 112 F x-value p x = interp 112 (fun y => F y-value p y) x := by
    conv => lhs;rhs;rw [← value_exact hp x]
    rw [Hol.weights,Hol.weights,Hol.weights,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  exact (Hol.interpolation_bound (by decide : 0 < 112) hx (F:=fun y => F y-value p y)
    (b:=3/2^69) h).trans (by norm_num)

theorem certificate (hc : Checked m F) (hl : L ∈ Icc (78:ℝ) 128) :
    |compressed F L-value (formula m) (parameter L)| ≤ 24/2^68 := by
  have ht := fits m
  apply propagated ht.1 (Canopy.inside hl)
  intro j hj
  exact (abs_sub_le _ _ _).trans ((add_le_add (hc j hj) (ht.2 j hj)).trans (by norm_num))

end
end VortexM2.ShortFit
