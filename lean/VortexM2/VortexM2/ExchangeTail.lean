import VortexM2.ExchangeEndpoint

open Set MeasureTheory Filter
namespace VortexM2.Exchange
noncomputable section
open Sector

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C D : ℝ → ℝ}

open Bridge
variable {A H : Wall.Poly} {M : ℝ}

theorem from_nodes (ha : Atlas.test A = true) (hd : Disk.audit A = true)
    (hg : Frame (Hol.source A) F M) (hm : 2 ≤ m) (he : residualCap ≤ ε)
    (h : Moments.Nodes m (Hol.source A) F H ε) : Hol.Nodes m (Hol.source A) F H ε :=
  FarQuad.nodes hd hg he (NearQuad.nodes hd hg he (Moments.nodes ha hg hm he h))

theorem from_density (hg : Frame P F M) (hv : Density.Certified P H) (he : residualCap ≤ ε)
    (hm : 1 ≤ m) (h : Density.Check m P F H ε) : Flat.Check m P F ε := by
  have hs : Window.Check m P F ε := by
    intro z hz
    have hx := (abs_add_le _ _).trans (add_le_add (Density.budget hg hv m hz) (h z hz))
    rw [sub_add_cancel] at hx
    unfold residualCap at he
    linarith only [hx,he]
  intro z hz
  rw [Primitive.model_eq hm]
  exact Window.check hg he hs z hz

theorem flat_two (h : Boxes.Second) : Flat.Check 2 P2 initialNewtonProfile residualCap := by
  apply from_density frame2 Density.two le_rfl (by decide)
  apply Hol.check2
  have he : Hol.source Density.a2 = P2 := by rw [Hol.source,Density.original2]
  have hk := endpoint_two h
  rw [← he] at hk ⊢
  exact from_nodes (M:=5*Real.pi) Atlas.test2 Disk.audit2 (by rw [he];exact frame2) le_rfl le_rfl hk

theorem flat_three (h : Boxes.Third) : Flat.Check 3 P3 Solo.F (24/100000000000) := by
  have hv : residualCap ≤ 24/100000000000 := by norm_num [residualCap]
  apply from_density frame3 Density.three hv (by decide)
  apply Hol.check3
  have he : Hol.source Density.a3 = P3 := by rw [Hol.source,Density.original3]
  have hk := endpoint_three h
  rw [← he] at hk ⊢
  exact from_nodes (M:=2*Real.pi) Atlas.test3 Disk.audit3 (by rw [he];exact frame3) (by decide) hv hk

theorem corner_bound (hg : Frame P F M) (hl : Flat.Lip P) (hm : m = 2 ∨ m = 3)
    (he : residualCap ≤ ε) (h : Flat.Check m P F ε)
    (hd : d ∈ Ioc 0 Real.pi) (hx : 128 ≤ endpointWeight d) :
    |Low.traceF m F d| ≤ ε := by
  have ht := Flat.scaled_bound he ⟨hd,hx⟩ h (Flat.total_error hg hl hm ⟨hd,hx⟩)
  have hp : 0 < endpointWeight d := by linarith only [hx]
  rw [Pivot.trace_eq hm hg.meas hg.cap hd,abs_div,abs_of_pos (by positivity :
    0 < 4*Real.pi*endpointWeight d),div_le_iff₀ (by positivity)]
  exact ht

end
end VortexM2.Exchange
