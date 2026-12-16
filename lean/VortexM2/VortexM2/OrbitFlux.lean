import VortexM2.OrbitUnit
import VortexM2.MomentsFlux

open Set MeasureTheory Filter
namespace VortexM2.Orbit
noncomputable section
open Sector
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m k n j : ℕ}

open Primitive (rad)

def flux (m : ℕ) (s r : ℝ) := ∑ k ∈ Finset.range m, effect m k s r

theorem flux_eq (hm : 1 ≤ m) (hs : Real.cos s < 1) (y : ℝ) :
    Primitive.fluxCol m s y = flux m s (rad m y) := by
  have h₀ : (m:ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have he : 2*height m y = ∑ _k ∈ Finset.range m, (1 - weight m y) := by
    rw [height,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
    ring
  rw [Primitive.fluxCol,he,Primitive.logs hm hs,Primitive.logs hm hs,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Primitive.block,Primitive.primitive,
    Primitive.primitive,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← effect_eq hm hi hs,Primitive.member,Primitive.member,Tail.rate]
  field_simp
  ring

theorem cosine_lt (hs : s ∈ Ioc 0 Real.pi) : Real.cos s < 1 :=
  lt_of_le_of_ne (Real.cos_le_one _) (fun e => hs.1.ne' ((Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith only [hs.1,Real.pi_pos] : -(2*Real.pi) < s)
      (by linarith only [hs.2,Real.pi_pos] : s < 2*Real.pi)).mp e))

theorem area (hm : 1 ≤ m) (hs : s ∈ Ioc 0 Real.pi) (F : ℝ → ℝ) :
    Moments.area m F s = flux m s (rad m (F s)) :=
  flux_eq hm (cosine_lt hs) _

end
end VortexM2.Orbit
