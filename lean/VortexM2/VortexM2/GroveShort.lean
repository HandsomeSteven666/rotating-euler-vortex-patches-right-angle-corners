import VortexM2.GroveTest

open Set MeasureTheory Filter
namespace VortexM2.Grove
noncomputable section
open Sector
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open BoundaryLog PanelTrace RootGrid
open Graded (actual table site windows place reproduce)

def Rest (G : ℝ → ℝ) := ∀ x ∈ Icc (-1:ℝ) 1, |G x-interp 64 G x| ≤ 5/10^13
def Before (m : ℕ) (F : ℝ → ℝ) := ∀ i < 7, Rest (actual m F i)

def Nodes (m : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ i < 10, ∀ j < 64, |short m F (site i j)-table m i (node 64 j)| ≤ 4/10^14

theorem sampled (hm : 2 ≤ m) (hf : Bridge.Frame P F M)
    (hc : ∀ i < 10, ∀ j < 64,
      Graded.mesh.LocalBound (Graded.density m F (site i j)) (3/10^14) ∧
      |Graded.value m F (site i j)-table m i (node 64 j)| ≤ 1/10^14) : Nodes m F := by
  intro i hi j hj
  have hd : site i j ∈ Ioc 0 Real.pi :=
    Limit.angle_phase (locate_mem windows hi (node_mem 64 j)).1
  obtain ⟨ht,he⟩ := hc i hi j hj
  exact (abs_sub_le _ _ _).trans ((add_le_add (Graded.price hm hf hd ht) he).trans (by norm_num))


theorem interpolate {p : List ℤ} (hp : p.length ≤ 64) (hr : Rest G)
    (hc : ∀ j < 64, |G (node 64 j)-Graded.polynomial p (node 64 j)| ≤ 4/10^14)
    (hx : x ∈ Icc (-1:ℝ) 1) : |G x-Graded.polynomial p x| ≤ 1/10^12 := by
  have he : interp 64 G x - Graded.polynomial p x = interp 64 (fun y => G y-Graded.polynomial p y) x := by
    conv => lhs;rhs;rw [← reproduce hp x]
    rw [Hol.weights,Hol.weights,Hol.weights,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
  have hi : |interp 64 G x-Graded.polynomial p x| ≤ 48/10^14 := by
    rw [he]
    apply le_of_sq_le_sq _ (by positivity)
    exact (Hol.interpolation_bound (by decide : 0 < 64) hx
      (F:=fun y => G y-Graded.polynomial p y) (b:=4/10^14) hc).trans (by norm_num)
  exact (abs_sub_le _ _ _).trans ((add_le_add (hr x hx) hi).trans (by norm_num))

def Close (m : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ i < 10, ∀ x ∈ Icc (-1:ℝ) 1, |actual m F i x-table m i x| ≤ 1/10^12

theorem close (hn : Nodes m F) (he : Before m F)
    (ha : ∀ {i}, 7 ≤ i → i < 9 → Graded.Remainder (actual m F i))
    (hb : Graded.Remainder (actual m F 9)) : Close m F := by
  intro i hi x hx
  have ht : Rest (actual m F i) := by
    rcases lt_or_ge i 7 with hu|hu
    · exact he i hu
    have hv : Graded.Remainder (actual m F i) := by
      rcases lt_or_ge i 9 with hl|hl
      · exact ha hu hl
      · rw [show i = 9 by omega];exact hb
    exact fun y hy => (hv y hy).trans (by norm_num)
  exact interpolate (Graded.length m hi) ht (hn i hi) hx

end
end VortexM2.Grove
