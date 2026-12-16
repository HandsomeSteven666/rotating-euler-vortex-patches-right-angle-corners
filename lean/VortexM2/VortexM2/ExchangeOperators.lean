import VortexM2.ExchangeRegular
import VortexM2.ExchangeEntry

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

def Column2 (i : Dozen.Id) (I : Bracket) : Prop :=
  Stable 2 Scalar.old shape2 (Dozen.ratio i) I ∨ Smooth 2 Scalar.old (Dozen.ratio i) I

def Column3 (I : Bracket) : Prop :=
  Stable 3 Solo.F shape3 Solo.ratio I ∨ Smooth 3 Solo.F Solo.ratio I

theorem Column2.holds {i : Dozen.Id} {I : Bracket} (h : Column2 i I) :
    (spread I).Holds (Dozen.q i) := h.elim stable_two smooth_two

theorem Column3.holds {I : Bracket} (h : Column3 I) :
    (spread I).Holds Solo.q := h.elim stable_three smooth_three

def Operator2 : Prop :=
  ∃ I : Dozen.Id → Bracket, (∀ i, Column2 i (I i)) ∧
    Partition (fun a b => ∃ j, (∀ d ∈ Ioc a b, slot j d) ∧
      Slab 2 Scalar.old (pair (spread ∘ I) j) (107/125) a b) lower Real.pi

def Operator3 : Prop :=
  ∃ I : Bracket, Column3 I ∧
    Partition (Slab 3 Solo.F (single (spread I)) (17/20)) lower Real.pi

theorem exact_two (h : Operator2) : Span.Exterior2 := by
  obtain ⟨I,he,ht⟩ := h
  intro d hd
  have hx := Span.outer_phase hd
  obtain ⟨a,b,hh,j,hs,hq⟩ := ht.locate hd
  have hc : (blend (spread ∘ I) d).Holds (Dozen.blend d) := by
    intro s hv
    exact ⟨Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
        mul_le_mul_of_nonneg_left ((he i).holds s hv).1 (Dozen.hat_pos i d),
      Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
        mul_le_mul_of_nonneg_left ((he i).holds s hv).2 (Dozen.hat_pos i d)⟩
  rw [blend_pair _ (hs d hh)] at hc
  exact row_bound (Or.inl rfl) Ridge.data2 hx (Clip.source2 d hx) (Clip.blend_int Crest.lower2 d)
    (by constructor <;> norm_num) hc (hq.row hh hx)

theorem exact_three (hr : Ridge.Trace3) (h : Operator3) : Span.Exterior3 := by
  obtain ⟨I,he,ht⟩ := h
  have hv : Margin.Center := ⟨fun d hd => (Crest.lower3 d hd).trans (le_abs_self _),hr⟩
  intro d hd
  have hx := Span.outer_phase hd
  obtain ⟨a,b,hh,hq⟩ := ht.locate hd
  have hc : (single (spread I) d).Holds (Clip.single d) := by
    intro s hs
    have hu : 0 ≤ Solo.u d := by have := hx.1; unfold Solo.u;positivity
    exact ⟨mul_le_mul_of_nonneg_left (he.holds s hs).1 hu,
      mul_le_mul_of_nonneg_left (he.holds s hs).2 hu⟩
  have ha : Solo.defect d = Clip.exactRow 3 Solo.F (Clip.single d) d := by
    funext s
    rw [Solo.defect,Clip.exactRow,Clip.single,mul_assoc (d*Solo.B d)]
  rw [ha]
  exact row_bound (Or.inr rfl) Ridge.data3 hx (Clip.source3 d hx)
    (Clip.single_int (Margin.estimates hv) d) (by constructor <;> norm_num) hc (hq.row hh hx)

theorem complete_rows (hr : Primitive.Bands 2 initialNewtonProfile residualCap) (hc : Boxes.Second)
    (hb : Operator2) (ht : Primitive.Bands 3 Solo.F (24/100000000000)) (hd : Boxes.Third)
    (hz : Operator3) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_span (trace_two hr hc) (exact_two hb)
    (trace_three ht hd) (exact_three (trace_three ht hd) hz) m hm

end
end VortexM2.Exchange
