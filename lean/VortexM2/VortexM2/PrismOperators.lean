import VortexM2.PrismSlab
import VortexM2.PrismCap

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Sector Exchange

def Rows2 : Prop :=
  ∃ I : Dozen.Id → Bracket, Columns2 I ∧
    Partition (fun a b => ∃ j, (∀ d ∈ Ioc a b, slot j d) ∧
      Zone 2 Scalar.old (pair (spread ∘ I) j) start2 (107/125) a b) Exchange.lower Real.pi

def Rows3 : Prop :=
  ∃ I : Bracket, Columns3 I ∧
    Partition (Zone 3 Solo.F (Exchange.single (spread I)) start3 (17/20)) Exchange.lower Real.pi

theorem finish_two (h : Rows2) : Span.Exterior2 := by
  obtain ⟨I,he,ht⟩ := h
  have hδ : start2 ∈ Icc 0 Real.pi := by
    unfold start2;constructor <;> linarith only [Real.pi_gt_three]
  intro d hd
  have hx := Span.outer_phase hd
  obtain ⟨a,b,hh,j,hs,hq⟩ := ht.locate hd
  have hv := hq.full (M:=256) hδ (by norm_num) tip_prices.1
  exact row_bound (Or.inl rfl) Ridge.data2 hx (Clip.source2 d hx) (Clip.blend_int Crest.lower2 d)
    (by constructor <;> norm_num) (he.holds (hs d hh)) (hv.row hh hx)

theorem finish_three (hr : Ridge.Trace3) (h : Rows3) : Span.Exterior3 := by
  obtain ⟨I,he,ht⟩ := h
  have hδ : start3 ∈ Icc 0 Real.pi := by
    unfold start3;constructor <;> linarith only [Real.pi_gt_three]
  have hv : Margin.Center := ⟨fun d hd => (Crest.lower3 d hd).trans (le_abs_self _),hr⟩
  intro d hd
  have hx := Span.outer_phase hd
  obtain ⟨a,b,hh,hq⟩ := ht.locate hd
  have ht' := hq.full (M:=12) hδ (by norm_num) tip_prices.2
  have ha : Solo.defect d = Clip.exactRow 3 Solo.F (Clip.single d) d := by
    funext s
    rw [Solo.defect,Clip.exactRow,Clip.single,mul_assoc (d*Solo.B d)]
  rw [ha]
  exact row_bound (Or.inr rfl) Ridge.data3 hx (Clip.source3 d hx)
    (Clip.single_int (Margin.estimates hv) d) (by constructor <;> norm_num)
    (he.holds hx.1) (ht'.row hh hx)

end
end VortexM2.Prism
