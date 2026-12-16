import VortexM2.ExchangeCharge

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

open Pivot
variable {I : Bracket}

def Price (m : ℕ) (F : ℝ → ℝ) (I : Bracket) (d r p x z : ℝ) : Prop :=
  ∃ l h, Table (Load m F I d r p x) 0 Real.pi l h ∧ h ≤ z

def Row (m : ℕ) (F : ℝ → ℝ) (I : Bracket) (z d : ℝ) : Prop :=
  ∃ r ∈ Ioc (0:ℝ) d, ∃ p ∈ Ioc (0:ℝ) Real.pi, ∃ a b,
    Table (fun s l h => massTerm m F d r p s ∈ Icc l h) 0 Real.pi a b ∧
    Price m F I d r p (a-4*(p/d)) (room d r p z a) ∧
    Price m F I d r p (b+4*(r/d)) (room d r p z a)

theorem row_bound (hm : m = 2 ∨ m = 3) (hf : Ridge.Data F) (hd : d ∈ Ioc 0 Real.pi)
    (hi : Clip.SourceInt m F d) (hc : Integrable C phaseMeasure) (hz : z ∈ Icc 0 1)
    (he : I.Holds C) (ht : Row m F I z d) :
    (∫ s, |Clip.exactRow m F C d s| ∂phaseMeasure) ≤ |d * Scalar.total m F d| * z := by
  obtain ⟨r,hr,p,hp,a,b,ha,⟨_,_,hl,hu⟩,_,_,hj,hk⟩ := ht
  obtain ⟨h1,h2⟩ := row_integrable hm hf hd hr hp.1 hi
  have hh : Check m F C d z r p a b :=
    ⟨hr,hp,(ha.integral h1.aestronglyMeasurable
      (Eventually.of_forall fun _ _ _ h => h)).2,
      (charge hl he h2 hc).trans hu,(charge hj he h2 hc).trans hk⟩
  exact Clip.check hf hd hz hi hc
    (Clip.endpoints hf hd hi hc (to_bounds hm hd (Filter.EventuallyEq.rfl) hh))

def Two : Prop :=
  ∃ I : Dozen.Id → Bracket, (∀ i, (I i).Verified 2 Scalar.old (Dozen.ratio i)) ∧
    ∀ d ∈ Span.outer, Row 2 Scalar.old (blend I d) (107/125) d

def Three : Prop :=
  ∃ I : Bracket, I.Verified 3 Solo.F Solo.ratio ∧
    ∀ d ∈ Span.outer, Row 3 Solo.F (single I d) (17/20) d

theorem exterior_two (h : Two) : Span.Exterior2 := by
  obtain ⟨I,he,hh⟩ := h
  intro d hd
  have hx := Span.outer_phase hd
  exact row_bound (Or.inl rfl) Ridge.data2 hx (Clip.source2 d hx) (Clip.blend_int Crest.lower2 d)
    (by constructor <;> norm_num) (blend_holds he d) (hh d hd)

theorem exterior_three (ht : Ridge.Trace3) (h : Three) : Span.Exterior3 := by
  obtain ⟨I,he,hh⟩ := h
  have hv : Margin.Center := ⟨fun d hd => (Crest.lower3 d hd).trans (le_abs_self _),ht⟩
  intro d hd
  have hx := Span.outer_phase hd
  have ha : Solo.defect d = Clip.exactRow 3 Solo.F (Clip.single d) d := by
    funext s
    rw [Solo.defect,Clip.exactRow,Clip.single,mul_assoc (d*Solo.B d)]
  rw [ha]
  exact row_bound (Or.inr rfl) Ridge.data3 hx (Clip.source3 d hx)
    (Clip.single_int (Margin.estimates hv) d)
    (by constructor <;> norm_num) (single_holds he hx.1) (hh d hd)

end
end VortexM2.Exchange
