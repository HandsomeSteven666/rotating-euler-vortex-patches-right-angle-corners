import VortexM2.ArchPanels

open Set MeasureTheory Filter
namespace VortexM2.Arch
open Band Sector Source Wedge
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w : ℝ} {G L U : ℝ → ℝ}

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem one : (∫ t in (0:ℝ)..(1), baseline t) ≤ -1 := by
  have h := cert_ok (b := 1) (c := -1) (p := ⟨0/10^6,(-129274)/10^5⟩)
    (ps := [
      ⟨1000000/10^6,(-126188)/10^5⟩])
    (by norm_num [roof]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem seven : (∫ t in (0:ℝ)..(7/2), baseline t) ≤ -1 := by
  have h := cert_ok (b := 7/2) (c := -1) (p := ⟨0/10^6,(-129274)/10^5⟩)
    (ps := [
      ⟨583333/10^6,(-137394)/10^5⟩,
      ⟨1166667/10^6,(-117165)/10^5⟩,
      ⟨1750000/10^6,(-65032)/10^5⟩,
      ⟨2333333/10^6,(16995)/10^5⟩,
      ⟨2916667/10^6,(127288)/10^5⟩,
      ⟨3500000/10^6,(273245)/10^5⟩])
    (by norm_num [roof]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem last : (∫ t in (0:ℝ)..(44999/10000), baseline t) ≤ 79/100 := by
  have h := cert_ok (b := 44999/10000) (c := 79/100) (p := ⟨0/10^6,(-129274)/10^5⟩)
    (ps := [
      ⟨339497/10^6,(-136966)/10^5⟩,
      ⟨665680/10^6,(-136424)/10^5⟩,
      ⟨978550/10^6,(-127158)/10^5⟩,
      ⟨1278107/10^6,(-109656)/10^5⟩,
      ⟨1564349/10^6,(-85019)/10^5⟩,
      ⟨1837278/10^6,(-54584)/10^5⟩,
      ⟨2096893/10^6,(-19662)/10^5⟩,
      ⟨2343195/10^6,(18623)/10^5⟩,
      ⟨2576183/10^6,(59389)/10^5⟩,
      ⟨2795858/10^6,(102002)/10^5⟩,
      ⟨3002219/10^6,(146057)/10^5⟩,
      ⟨3195266/10^6,(191345)/10^5⟩,
      ⟨3375000/10^6,(237834)/10^5⟩,
      ⟨3541420/10^6,(285651)/10^5⟩,
      ⟨3694527/10^6,(335080)/10^5⟩,
      ⟨3834320/10^6,(386574)/10^5⟩,
      ⟨3960799/10^6,(440792)/10^5⟩,
      ⟨4073964/10^6,(498666)/10^5⟩,
      ⟨4173817/10^6,(561525)/10^5⟩,
      ⟨4260355/10^6,(631325)/10^5⟩,
      ⟨4333580/10^6,(711103)/10^5⟩,
      ⟨4393491/10^6,(805935)/10^5⟩,
      ⟨4440089/10^6,(925325)/10^5⟩,
      ⟨4473373/10^6,(1090584)/10^5⟩,
      ⟨4493343/10^6,(1369674)/10^5⟩,
      ⟨4499900/10^6,(2209928)/10^5⟩])
    (by norm_num [roof]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem total :
    IntervalIntegrable baseline volume 0 roof ∧ (∫ t in (0:ℝ)..roof, baseline t) ≤ 4/5 := by
  have i := Panels.before 8 (by norm_num [roof] : 0 < roof) (sub_lt_self _ Panels.cut_pos)
  obtain ⟨j,h⟩ := Panels.close_tail (by decide : 1 ≤ 8) (by norm_num [roof] : roof ∈ Icc 4 6)
  have h' : (∫ t in (0:ℝ)..(roof-Panels.cut), baseline t) ≤ 79/100 := by
    rw [show roof-Panels.cut = 44999/10000 by norm_num [roof,Panels.cut]]
    exact last
  refine ⟨i.trans j,?_⟩
  rw [baseline,← intervalIntegral.integral_add_adjacent_intervals i j]
  unfold baseline at h'
  linarith only [h,h']

#print axioms total

end
end VortexM2.Arch
