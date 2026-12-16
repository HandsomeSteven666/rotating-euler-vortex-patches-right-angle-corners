import VortexM2.RelayLookup
import VortexM2.RelayGrids

open Set MeasureTheory Filter
namespace VortexM2.Relay
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}

structure Cache where
  upper : ℕ → ℕ → ℤ
  lower : ℕ → ℕ → ℤ

def Checked (m : ℕ) (F : ℝ → ℝ) (C : Cache) : Prop :=
  ∀ j ≤ 25, Run late m F j 0 (C.upper j) ∧
    Run early m F j (C.upper j late.count) (C.lower j)

def built (m : ℕ) (F : ℝ → ℝ) : Cache :=
  let upper := fun j => build late m F j 0
  ⟨upper,fun j => build early m F j (upper j late.count)⟩

theorem built_ok (m : ℕ) (F : ℝ → ℝ) : Checked m F (built m F) :=
  fun _ _ => ⟨build_ok _ _ _ _ _,build_ok _ _ _ _ _⟩

def cachedMoment (C : Cache) (m : ℕ) (F : ℝ → ℝ) (h : ℝ) (j : ℕ) :=
  if h ≤ 1/8 then lookup early m F j (C.lower j) h
  else lookup late m F j (C.upper j) h

variable {C : Cache}

theorem moment_error (ht : Atlas.test A = true) (hg : Bridge.Frame (Hol.source A) F M)
    (hm : m ∈ Icc 2 3) (hc : Checked m F C)
    (ha : 1/2^200 ≤ h) (hb : h ≤ Real.pi) (hj : j ≤ 25) :
    |moment m F h j - cachedMoment C m F h j| ≤ 4*modeUnit := by
  obtain ⟨hu,hl⟩ := hc j hj
  have hi := Accurate.start m j F
  have hs : j ≤ 30 := by omega
  rw [cachedMoment]
  split
  · next h₀ =>
    have he := hu.finish ht hg hm hs late_ok hi
    exact hl.error ht hg hm hs early_ok he (by rw [early_count];decide)
      (by rw [late_count,early_count]) ha h₀
  · next h₀ =>
    exact hu.error ht hg hm hs late_ok hi (by rw [late_count];decide)
      (by rw [late_count];decide) (le_of_not_ge h₀) hb

end
end VortexM2.Relay
