import VortexM2.RelayCells

open Set MeasureTheory Filter
namespace VortexM2.Relay
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}

variable {q : Grid a b} {l u : ℕ}

def findCell (q : Grid a b) (h : ℝ) (l u : ℕ) : ℕ → ℕ
  | 0 => l
  | n+1 => let c := (l+u)/2
           if h < q.edge c then findCell q h l c n else findCell q h c u n

def Hit (q : Grid a b) (h : ℝ) (i : ℕ) : Prop :=
  q.edge i ≤ h ∧ h ≤ q.edge (i+1)

theorem search (h₀ : q.edge l ≤ h) (h₁ : h ≤ q.edge u)
    (hu : l < u) (hn : u-l ≤ 2^n) :
    let i := findCell q h l u n
    l ≤ i ∧ i < u ∧ Hit q h i := by
  induction n generalizing l u with
  | zero =>
    rw [pow_zero] at hn
    have he : u = l+1 := by omega
    subst u
    exact ⟨le_rfl,hu,h₀,h₁⟩
  | succ n ih =>
    rw [pow_succ] at hn
    rw [findCell]
    dsimp only
    split
    · next hle =>
      have he : l < (l+u)/2 := by
        by_contra! hf
        have hx : (l+u)/2 = l := by omega
        rw [hx] at hle
        exact not_lt.mpr h₀ hle
      obtain ⟨ha,hb,hc⟩ := ih h₀ hle.le he (by omega)
      exact ⟨ha,by omega,hc⟩
    · next hle =>
      obtain ⟨ha,hb,hc⟩ := ih (not_lt.mp hle) h₁ (by omega) (by omega)
      exact ⟨by omega,hb,hc⟩

theorem search_grid (q : Grid a b) (hc : 0 < q.count) (hb : q.count ≤ 32768)
    (ha : a ≤ h) (hh : h ≤ b) :
    let i := findCell q h 0 q.count 15
    i < q.count ∧ Hit q h i := by
  exact (search (q:=q) (q.start.trans_le ha) (hh.trans_eq q.stop.symm) hc
    (n:=15) (by rw [Nat.sub_zero];exact hb)).2

end
end VortexM2.Relay
