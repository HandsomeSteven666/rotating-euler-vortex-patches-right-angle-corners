import VortexM2.TangentBranch

open Set MeasureTheory Filter
namespace VortexM2.Tangent
noncomputable section
open Sector BoundaryLog
open scoped ComplexConjugate

variable {d s r a b h x y t L M ε δ : ℝ} {m k n j i : ℕ} {F : ℝ → ℝ} {A : Wall.Poly}
variable {z c : ℂ} {α : ℤ}
variable {u v : ℂ} {w e : ℝ} {P : ℝ → ℝ}
variable {X Y Z U V W B : ℂ}
open Primitive (rad)

theorem paired (hm : m ∈ Icc 2 3) (hg : Bridge.Frame P F y) (hd : d ∈ Ioc 0 Real.pi)
    (hl : d ≤ 1/2^108) (hf : 1/2^300 ≤ d/2^100) (hs : Retained d s) (hw : s ≤ 96*d) :
    |nearPair (mfoldPolarPoint m d (F d)) (polarUnit (s/m)) (rad m (F s)) -
      (half m s (s+d) (F s) (F d) + half m s (s-d) (F s) (F d)).re| ≤ 2^32*d^2 := by
  have hp : |s+d| ∈ Icc (pad d) (97*d) := by
    rw [abs_of_pos (add_pos hs.phase.1 hd.1),mem_Icc]
    exact ⟨by linarith only [hs.start,hd.1],by linarith only [hw]⟩
  have hn : |s-d| ∈ Icc (pad d) (97*d) := by
    refine ⟨hs.center,abs_le.mpr ?_⟩
    constructor <;> linarith only [hw,hs.phase.1,hd.1]
  have hy : F s ∈ Icc 0 (5*s) := ⟨(hg.cap s hs.phase).1,(hg.cap s hs.phase).2.2⟩
  have ht : F d ∈ Icc 0 (5*d) := ⟨(hg.cap d hd).1,(hg.cap d hd).2.2⟩
  have hu := motion_le m d ht.1
  have hv : ‖conj (mfoldPolarPoint m d (F d))‖ ≤ 1 := by rwa [Complex.norm_conj]
  obtain ⟨h₀,h₁,h₂⟩ := clearance hm hg hd hs 0
  have hi : s ∈ Ioc 0 (96*d) := ⟨hs.phase.1,hw⟩
  have h1 := branch hm hd hl hf hi hp hy ht hu (shifted m 0 s d (F d)) h₀ h₁
  have h2 := branch hm hd hl hf hi hn hy ht hv (reversed m 0 s d (F d)) h₀ h₂
  rw [← show Orbit.angle m 0 s = s/m by rw [Orbit.angle,Nat.cast_zero,mul_zero,zero_add],
    nearPair,← Complex.sub_re,add_sub_add_comm]
  exact (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans
    ((add_le_add h1 h2).trans_eq (by ring)))

end
end VortexM2.Tangent
