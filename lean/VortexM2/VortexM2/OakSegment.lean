import VortexM2.OakLog

open Filter Set
namespace VortexM2.Oak
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {w v : Packet} {ε δ : ℝ}

theorem pair_bound (hp : Profile m F M) (hd : d ∈ Ioc 0 Real.pi)
    (ha : start ≤ a) (hx : x ∈ Icc a (ceiling d))
    (hc : ∀ p, Check (w k p) m k F d x p ε δ) :
    ∃ u, HasDerivAt (fun y => Ash.branch m k F d y (packet w)) u x ∧
      x*|pieceAt m F d k x-u| ≤ 2*(ε*budget a+δ) := by
  have ht := Icc_subset_Icc (Lime.begins.trans ha) le_rfl hx
  have hx' := Clover.floor_pos.trans_le ht.1
  have hh := Lime.pair_bound (pack:=Maple.scaled m d (Ash.packAt m d (packet w)))
    (k:=k) (ε:=ε/x) (δ:=δ/x) (Lime.budget_mono hx.1) hp hd ht (fun p =>
      Maple.sound hp.graph hd ht (Ash.sound hp.order.1 hd.1 hx' (sound hx' (hc p))))
  obtain ⟨u,hD,hu⟩ := hh
  exact ⟨u,hD,(mul_le_mul_of_nonneg_left hu hx'.le).trans_eq (by field_simp)⟩

theorem nonnegative (a : ℝ) : 0 ≤ budget a := by
  unfold budget
  split_ifs <;> norm_num

theorem segment (hp : Profile m F M) (hd : late d)
    (ha : start ≤ a) (hab : a ≤ b) (hb : b ≤ 96)
    (he : 0 ≤ ε) (hf : 0 ≤ δ)
    (hc : ∀ x ∈ Icc a b, ∀ p, Check (w 0 p) m 0 F d x p ε δ) :
    Track (main m F d) a b (Elm.value m F (packet w) d b-Elm.value m F (packet w) d a)
      (loss a b (2*(ε*budget a+δ))) := by
  have hu := nonnegative a
  apply weighted (Clover.floor_pos.trans_le (Lime.begins.trans ha)) hab (by positivity)
  intro x hx
  exact pair_bound hp hd.phase ha (Icc_subset_Icc le_rfl (hb.trans_eq hd.ceiling_eq.symm) hx)
    (hc x hx)

theorem full (hp : Profile m F M) (hd : d ∈ Ioc 0 Real.pi)
    (ha : start ≤ a) (hab : a ≤ b) (hb : b ≤ ceiling d)
    (he : 0 ≤ ε) (hf : 0 ≤ δ)
    (hc : ∀ x ∈ Icc a b, ∀ k < m, ∀ p, Check (w k p) m k F d x p ε δ) :
    Ash.Path m F d a b (packet w) (packet w) 0 (loss a b (m*(2*(ε*budget a+δ)))) := by
  have hu := nonnegative a
  rw [Ash.Path,add_zero]
  apply weighted (Clover.floor_pos.trans_le (Lime.begins.trans ha)) hab (by positivity)
  intro x hx
  let f := fun k y => Ash.branch m k F d y (packet w)
  let g := fun k => deriv (f k) x
  have hh (k : ℕ) (hk : k ∈ Finset.range m) :
      HasDerivAt (f k) (g k) x ∧ x*|pieceAt m F d k x-g k| ≤ 2*(ε*budget a+δ) := by
    obtain ⟨u,hD,ht⟩ := pair_bound hp hd ha (Icc_subset_Icc le_rfl hb hx)
      (hc x hx k (Finset.mem_range.mp hk))
    rw [show g k = u from hD.deriv]
    exact ⟨hD,ht⟩
  refine ⟨_,HasDerivAt.sum (A:=f) (A':=g) (u:=Finset.range m) (fun i hi => (hh i hi).1),?_⟩
  change x*|(∑ k ∈ Finset.range m, pieceAt m F d k x)-∑ k ∈ Finset.range m, g k| ≤ _
  rw [← Finset.sum_sub_distrib]
  have hx' := Clover.floor_pos.trans_le ((Lime.begins.trans ha).trans hx.1)
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hx'.le).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun k hk => (hh k hk).2)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

end
end VortexM2.Oak
