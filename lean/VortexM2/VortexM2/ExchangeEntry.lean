import VortexM2.ExchangeRows
import VortexM2.Stage78

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

theorem trace_two (hr : Primitive.Bands 2 initialNewtonProfile residualCap) (hc : Boxes.Second) :
    Dozen.Trace := by
  have hs : Polar.Rest2 :=
    ⟨hr,ScaleExp.fixed_two (Boxes.test2 hc),fun j hj _ => Batch.second176 j hj⟩
  have hv := FarQuad.trace2 (NearQuad.trace2 (Moments.trace2
    (FastQ.trace2 (Polar.trace2 (Polar.rest2 hs)))))
  have hd : Density.Trace 2 Bridge.P2 initialNewtonProfile Density.h2 residualCap :=
    ⟨hv.1,Hol.check2 hv.2⟩
  have hu := Window.trace Bridge.frame2 le_rfl (Density.trace Bridge.frame2 Density.two le_rfl hd)
  exact Flat.trace2 ((Primitive.trace_iff (Or.inl rfl) _ _ _).mpr hu)

theorem trace_three (ht : Primitive.Bands 3 Solo.F (24/100000000000)) (hd : Boxes.Third) :
    Ridge.Trace3 := by
  have hs : Straight.Rest3 :=
    ⟨ht,ScaleExp.fixed_three (Boxes.test3 hd),fun j hj _ => Batch.third176 j hj⟩
  have hv := FarQuad.trace3 (NearQuad.trace3 (Moments.trace3
    (FastQ.trace3 (Polar.trace3 (Straight.rest3 hs)))))
  have hj : Density.Trace 3 Bridge.P3 Solo.F Density.h3 (24/100000000000) :=
    ⟨hv.1,Hol.check3 hv.2⟩
  have hu := Window.trace Bridge.frame3 (by norm_num [residualCap])
    (Density.trace Bridge.frame3 Density.three (by norm_num [residualCap]) hj)
  exact Flat.trace3 ((Primitive.trace_iff (Or.inr rfl) _ _ _).mpr hu)

theorem close (hr : Primitive.Bands 2 initialNewtonProfile residualCap) (hc : Boxes.Second)
    (hb : Two) (ht : Primitive.Bands 3 Solo.F (24/100000000000)) (hd : Boxes.Third)
    (hz : Three) (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_span (trace_two hr hc) (exterior_two hb)
    (trace_three ht hd) (exterior_three (trace_three ht hd) hz) m hm

end
end VortexM2.Exchange
