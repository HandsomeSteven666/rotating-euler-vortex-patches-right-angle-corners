import VortexM2.BoundaryLogModeDisc

open Set MeasureTheory Filter
namespace VortexM2.BoundaryLog
noncomputable section
open Sector
open Primitive (rad)
variable {d t s r y b x w a : ℝ} {m k : ℕ} {F : ℝ → ℝ} {z c : ℂ}

open scoped ComplexConjugate

variable {u : ℂ} {g h : ℝ} {j n : ℕ} {P : ℝ → ℝ}

variable {v : ℂ} {L R e : ℝ}

variable {A : Wall.Poly} {Z X Y : ℂ} {M : ℝ} {f g₁ : ℂ → ℂ}


theorem mode_measure (hh : 0 < h) :
    phaseMeasure.restrict (Ioi h) = volume.restrict (Ioc h Real.pi) := by
  have he : Ioi h ∩ Ioc 0 Real.pi = Ioc h Real.pi := by
    ext s
    simp only [mem_inter_iff,mem_Ioc,mem_Ioi]
    exact ⟨fun hc => ⟨hc.1,hc.2.2⟩,fun hc => ⟨hc.1,hh.trans hc.1,hc.2⟩⟩
  rw [phaseMeasure,Measure.restrict_restrict measurableSet_Ioi,he]

theorem moment_interval (hh : 0 < h) (hp : h ≤ Real.pi) (m j : ℕ) (F : ℝ → ℝ) :
    moment m F h j = ∫ s in h..Real.pi, modes m F h s j := by
  rw [moment,mode_measure hh,intervalIntegral.integral_of_le hp]

theorem mode_interval (hm : 1 ≤ m) (hf : Measurable F) (hh : 0 < h)
    (ha : h ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) (j : ℕ) :
    IntervalIntegrable (fun x => modes m F h x j) volume a b := by
  have hi := modes_int hm hf hh j
  unfold IntegrableOn at hi
  rw [mode_measure hh] at hi
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact IntegrableOn.mono_set hi (Ioc_subset_Ioc ha hb)

def modeUnit : ℝ := 8/32^64*2^42

theorem Grid.mode_cost (q : Grid a b) (ht : Atlas.test A = true)
    (hg : Bridge.Frame (Hol.source A) F M) (hm : m ∈ Icc 2 3)
    (hh : 0 < h) (ha : h ≤ a) (hb : b ≤ Real.pi) (hj : j ≤ 30)
    (hc : ∀ i < q.count, 0 < q.width i →
      q.width i*((32+1)/4)*aperture (Moments.mid (q.edge i) (q.width i))
        ≤ Moments.mid (q.edge i) (q.width i)) :
    |(∫ s in a..b, modes m F h s j) - q.eval (fun s => modes m F h s j)| ≤ (b-a)*modeUnit := by
  have hn : 1 ≤ m := le_trans (by decide) hm.1
  apply q.integrate (fun _ _ hl he hu =>
    mode_interval hn hg.meas hh (ha.trans hl) he (hu.trans hb) j)
  intro i hi hw
  have he : q.edge i + q.width i ≤ Real.pi := (q.last i).trans_le ((q.right hi).trans hb)
  have hu := mode_disc ht hg hm hh (ha.trans (q.left i)) he hw hj (hc i hi hw)
  have hv := hu.cost (by norm_num) hw
  rw [q.last] at hv
  exact hv

end
end VortexM2.BoundaryLog
