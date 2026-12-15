import VortexM2.PoleExponential

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def weight_loData : Wall.Poly := [81854876586983373324792383089117,0,-620114318262088719208925739981825,0,3179533804088515061857678382945490,0,-4739353219926139477057136035832450,0,1675943400134193167627974057709745,0,408863110867465120667091452682675,0,111469733147721951863959782887280,0,23607673551126551358213184396800,0,2989843286689291741607787356160,0,199610303689930053937147084800,0,5486221843747770807597662208]

theorem weight_lo (hx : x ∈ Icc 0 1) :
    light x ≤ P5 (right x) := by
  have h : Wall.scan weight_loData 0 8 8 = true := by decide +kernel
  have hh := Wall.scan_ok h (by decide) (by decide) (z := x) (by norm_num at hx ⊢; exact hx)
  rw [Int.cast_zero] at hh
  have he : Wall.val weight_loData x = 125000000000000000000000000000000000 * ((P5 (right x)) - (light x)) := by
    norm_num [weight_loData,Wall.val,light,P5,P4,P3,P2,right,hi]
    ring
  linarith only [he,hh]

def weight_hiData : Wall.Poly := [37976106893603766687109375,0,445204284058969198591437500,0,-2216632031247813122196058750,0,3392953647394978445993847700,0,-1255561645120996888379377921,0,-314632129182681945662227816,0,-37959926150171097393894776,0,-2149576717252435137838816,0,-46729928635922502996496]

theorem weight_hi (hx : x ∈ Icc 0 1) :
    P4 (left x) ≤ heavy x := by
  have h : Wall.scan weight_hiData 0 8 8 = true := by decide +kernel
  have hh := Wall.scan_ok h (by decide) (by decide) (z := x) (by norm_num at hx ⊢; exact hx)
  rw [Int.cast_zero] at hh
  have he : Wall.val weight_hiData x = 98304000000000000000000000000 * ((heavy x) - (P4 (left x))) := by
    norm_num [weight_hiData,Wall.val,heavy,P4,P3,P2,left,lo]
    ring
  linarith only [he,hh]

def density (s : ℝ) := weight 4 (center s)

theorem weight_bounds (hs : s ∈ Ioc 0 Real.pi) :
    density s ∈ Icc (light (coord s)) (heavy (coord s)) := by
  have h := profile hs
  have hx := limits ⟨hs.1.le,hs.2⟩
  have ha : 0 ≤ 1-coord s^2 := by linarith only [pow_le_pow_left₀ hx.1 hx.2 2]
  have hb : 0 ≤ left (coord s) := by unfold left lo; positivity
  have hc : 0 ≤ right (coord s) := by unfold right hi; positivity
  rw [density,weight]
  constructor
  · apply ((weight_lo hx).trans (p5 hc)).trans
    rw [Real.exp_le_exp,right]
    norm_num
    linarith only [h.2]
  apply le_trans _ ((p4 hb).trans (weight_hi hx))
  rw [Real.exp_le_exp,left]
  norm_num
  linarith only [h.1]

#print axioms weight_bounds

end
end VortexM2.Pole
