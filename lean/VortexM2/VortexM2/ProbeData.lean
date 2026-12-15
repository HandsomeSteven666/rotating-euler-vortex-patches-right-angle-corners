import VortexM2.ProbeCert

open Set MeasureTheory Filter
namespace VortexM2.Probe
open Band Sector Source
noncomputable section
variable {m : ℕ} {M κ d t y s r a b v x z u p q k w c : ℝ} {G L U : ℝ → ℝ}

set_option maxRecDepth 4096
set_option maxHeartbeats 2200000

theorem early : (∫ y in (0:ℝ)..(3/2), value false y) ≤ -6/5 := by
  have h := cert_ok (flag := false) (b := 3/2) (c := -6/5)
    (p := ⟨0/10^6,(-1146411)/10^6⟩)
    (ps := [
      ⟨750000/10^6,(-1421822)/10^6⟩,
      ⟨1500000/10^6,(-1260853)/10^6⟩])
    (by norm_num [roof]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem flat : (∫ y in (0:ℝ)..(40999/10000), value false y) ≤ -121/100 := by
  have h := cert_ok (flag := false) (b := 40999/10000) (c := -121/100)
    (p := ⟨0/10^6,(-1146411)/10^6⟩)
    (ps := [
      ⟨683317/10^6,(-1409729)/10^6⟩,
      ⟨1366633/10^6,(-1335788)/10^6⟩,
      ⟨2049950/10^6,(-730140)/10^6⟩,
      ⟨2733267/10^6,(303888)/10^6⟩,
      ⟨3416583/10^6,(1540537)/10^6⟩,
      ⟨4099900/10^6,(2854273)/10^6⟩])
    (by norm_num [roof]) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem singular : (∫ y in (0:ℝ)..(40999/10000), value true y) ≤ -7/1000 := by
  have h := cert_ok (flag := true) (b := 40999/10000) (c := -7/1000)
    (p := ⟨0/10^6,(-1112988)/10^6⟩)
    (ps := [
      ⟨399750/10^6,(-1275629)/10^6⟩,
      ⟨779000/10^6,(-1352440)/10^6⟩,
      ⟨1137750/10^6,(-1308567)/10^6⟩,
      ⟨1476000/10^6,(-1125394)/10^6⟩,
      ⟨1793750/10^6,(-809807)/10^6⟩,
      ⟨2091000/10^6,(-389656)/10^6⟩,
      ⟨2367750/10^6,(101948)/10^6⟩,
      ⟨2624000/10^6,(638955)/10^6⟩,
      ⟨2859750/10^6,(1205862)/10^6⟩,
      ⟨3075000/10^6,(1796299)/10^6⟩,
      ⟨3269750/10^6,(2410839)/10^6⟩,
      ⟨3444000/10^6,(3055704)/10^6⟩,
      ⟨3597750/10^6,(3742748)/10^6⟩,
      ⟨3731000/10^6,(4491005)/10^6⟩,
      ⟨3843750/10^6,(5330760)/10^6⟩,
      ⟨3936000/10^6,(6312943)/10^6⟩,
      ⟨4007750/10^6,(7532824)/10^6⟩,
      ⟨4059000/10^6,(9203766)/10^6⟩,
      ⟨4089750/10^6,(12005673)/10^6⟩,
      ⟨4099900/10^6,(21275053)/10^6⟩])
    (by norm_num [roof]) (by decide +kernel)
  norm_num at h ⊢
  exact h

#print axioms singular
#print axioms flat

end
end VortexM2.Probe
