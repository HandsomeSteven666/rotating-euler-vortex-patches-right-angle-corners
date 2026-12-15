import VortexM2.RankRows

open Set MeasureTheory
namespace VortexM2.Dozen
open Rank Scalar FiniteCert
noncomputable section
variable {d s t : ℝ}

abbrev Id := Fin 12
abbrev B := total 2 old
abbrev R := physical 2 old

/-- Twelve rows in the Chebyshev basis, with common denominator 1024. -/
def data : List (List ℤ) := [
  [-11299,24530,-18788,19718,-12081,7368,-3392,1132],
  [-116554,222619,-182582,137968,-84177,43089,-16421,3902],
  [-89391,171068,-135122,100858,-57204,27477,-9794,2321],
  [-20687,38822,-19375,10471,2289,-3723,1816,-22],
  [-9920,20509,-4615,6132,622,1703,-2612,1699],
  [-16570,35524,-19362,24957,-16550,14462,-8759,3225],
  [-2208,7387,2130,7781,-4642,4460,-1998,743],
  [3568,-1335,10463,5649,-1584,1603,-339,694],
  [-5292,17003,-7142,21924,-12576,8445,-4864,2632],
  [-2503,10063,-3275,14876,-6801,4742,-2945,1203],
  [-3345,10789,-5315,13202,-5751,4928,-2420,1252],
  [-2432,8201,-3805,10370,-4399,3774,-1873,952]]

theorem layout : data.length = 12 ∧ ∀ p ∈ data, p.length = 8 := by decide +kernel

def coord (s : ℝ) := s / (s+1/4)
def arg (s : ℝ) := (13/6)*coord s - 1

def poly (i : Id) (z : ℝ) :=
  ∑ j ∈ Finset.range 8, ((data.getD i []).getD j 0 : ℝ) * chebEval j z

def ratio (i : Id) (s : ℝ) := poly i (arg s) / (1024*(s+1/4)^2)
def v (i : Id) (s : ℝ) := ratio i s * (s * B s)

theorem shifted (hs : s ∈ Icc 0 Real.pi) : 0 < s+1/4 :=
  add_pos_of_nonneg_of_pos hs.1 (by norm_num)

theorem coord_cont : ContinuousOn coord (Icc 0 Real.pi) :=
  continuousOn_id.div (continuousOn_id.add continuousOn_const) fun _ hs => (shifted hs).ne'

theorem ratio_cont (i : Id) : ContinuousOn (ratio i) (Icc 0 Real.pi) := by
  have hp : Continuous (poly i) :=
    continuous_finset_sum _ fun j _ => continuous_const.mul (chebEval_continuous j)
  have hc : ContinuousOn arg (Icc 0 Real.pi) :=
    (continuousOn_const.mul coord_cont).sub continuousOn_const
  apply (hp.comp_continuousOn hc).div (continuousOn_const.mul
    ((continuousOn_id.add continuousOn_const).pow 2))
  intro t ht
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (shifted ht).ne')

#print axioms layout

end
end VortexM2.Dozen
