import VortexM2.LaburnumInputs

open Filter Set
namespace VortexM2.Laburnum
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Ash (major shift)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

open Frond (Pair Represents time)
open Petal (sub bounded mul sub_ok mul_ok)
open Cassis (Vector)
open Prunus (unit startCode twoCode threeCode)
variable {q q₁ q₂ : Pair} {f g : ℝ → ℂ} {w v : Vector}

theorem close (hp : Profile m F M) (hs : s ∈ Ioc 0 Real.pi)
    (hi : i < 9) (ht : Sap.time s ∈ Icc (knot i) (knot (i+1)))
    (hd : bounded (difference m i) 281 (2^150) = true) :
    ‖Ulmus.inner m F s - valueA m i (position i (Sap.time s))‖ ≤ 1/2^74 := by
  have hm : 2 ≤ (m:ℝ) := by exact_mod_cast hp.order.1
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := hp.order.1; omega)
  have hi' : i < 10 := by omega
  have hc := Aspen.accurate hp hs.1 (i:=i) (Or.inl ⟨hi',ht⟩)
  have ha := hc.angle
  have hv := hc.vector
  rw [Aspen.angleAt,if_pos hi'] at ha
  rw [Aspen.vectorAt,if_pos hi'] at hv
  have he := delta_bound hd (Frond.position_mem ht)
  rw [delta,Frond.time_eq] at he
  have hl := Maple.vector_size hp.order.1 hp.graph.frame hs
  have hf : |Stem.frequency i (Sap.time s)| ≤ 4 := by
    have ht' := abs_sub_le (Stem.frequency i (Sap.time s)) s 0
    rw [sub_zero,sub_zero,abs_of_pos hs.1] at ht'
    linarith only [ht',hs.2,Real.pi_lt_d2,ha]
  have h₁ := mul_le_mul ha hl (norm_nonneg _) (by norm_num)
  have h₂ := mul_le_mul hf hv (norm_nonneg _) (by norm_num)
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,← norm_mul] at h₁
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul] at h₂
  have hh := (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add h₂ h₁)) he)
  have hz (A B V : ℂ) (w : ℝ) :
      (w:ℂ)*(A-B)-((w:ℂ)-s)*A+((w:ℂ)*B-m*(V-1)) =
        m*(1+(↑(s/m:ℝ):ℂ)*A-V) := by
    push_cast
    field_simp
    ring
  rw [hz,norm_mul,Complex.norm_natCast] at hh
  rw [Ulmus.inner]
  linarith only [hh,mul_le_mul_of_nonneg_right hm
    (norm_nonneg (1+(↑(s/m:ℝ):ℂ)*Maple.vector m F s-valueA m i (position i (Sap.time s))))]

end
end VortexM2.Laburnum
