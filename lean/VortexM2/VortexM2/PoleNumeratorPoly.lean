import VortexM2.PoleWeight
import VortexM2.PoleTaylor

open Set MeasureTheory Filter
namespace VortexM2.Pole
open Sector Low Ceiling
noncomputable section
variable {m : ℕ} {d t y s r a b v x z u p q k w : ℝ} {G : ℝ → ℝ}

def ratio (x : ℝ) := 788/1000 + 144/1000*x^2 + 12/1000*x^4 + 53/1000*x^6
def num (x : ℝ) := 960/1000+280/1000*x^2+36/1000*x^4+101/1000*x^6
def sine (t : ℝ) := 1-t^2/6+t^4/120
def hyp (t : ℝ) := 1+t^2/6+t^4/120

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def ratio_polyData : Wall.Poly := [309082162893621417314423828125,15810935220798541097314423828125,-45577312913204806855931925781250,31674675500520652344068074218750,-5441069436419523110804412031250,47690086424693668825195587968750,-33110658137073292884342600775000,-23753803808519622196342600775000,5445710895751830307624563847125,11049471511523644131624563847125,-2438984175333543036709117304046,203997102906578979290882695954,47209681448263201373509526184,47209681448263201373509526184,4559392407078322694865118224,4559392407078322694865118224,202293861064908515471831184,202293861064908515471831184,3458014719058265221740704,3458014719058265221740704]

theorem ratio_poly (hx : x ∈ Icc 0 1) :
    ratio x * sine (31415/20000*(1-x)) ≤ (1+x)/2*lo x * hyp (left x) := by
  have h : Wall.scan ratio_polyData 0 10 10 = true := by decide +kernel
  have hh := Wall.scan_ok h (by decide) (by decide) (z := x) (by norm_num at hx ⊢; exact hx)
  rw [Int.cast_zero] at hh
  have he : Wall.val ratio_polyData x = 983040000000000000000000000000000 * (((1+x)/2*lo x * hyp (left x)) - (ratio x * sine (31415/20000*(1-x)))) := by
    norm_num [ratio_polyData,Wall.val,ratio,sine,lo,hyp,left]
    ring
  linarith only [he,hh]

def log_polyData : Wall.Poly := [3016548864,0,6248969728,0,-10045954560,0,4147862784,0,18778032000,0,-8951671104,0,1542307048,0,-4056334848,0,-681436224,0,-527874064,0,-88180128,0,-7146096,0,-7890481]

theorem log_poly (hx : x ∈ Icc 0 1) :
    num x ≤ 1386/1000-(1-ratio x^2)-32/100*(1-ratio x^2)^2 := by
  have h : Wall.scan log_polyData 0 4 4 = true := by decide +kernel
  have hh := Wall.scan_ok h (by decide) (by decide) (z := x) (by norm_num at hx ⊢; exact hx)
  rw [Int.cast_zero] at hh
  have he : Wall.val log_polyData x = 3125000000000 * ((1386/1000-(1-ratio x^2)-32/100*(1-ratio x^2)^2) - (num x)) := by
    norm_num [log_polyData,Wall.val,ratio,num]
    ring
  linarith only [he,hh]

end
end VortexM2.Pole
