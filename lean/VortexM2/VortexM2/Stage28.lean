import VortexM2.Stage27
import VortexM2.SoloSplit

namespace VortexM2

theorem strict_ge_three_of_scalar (hc : Solo.Center) (hs : Solo.Size)
    (hg : Solo.Gap) (hf : Solo.Flat) (m : ℕ) (hm : 3 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (4 ≤ m → 1/4 < Ω) :=
  strict_ge_three_of_rows (Solo.scalar hc hs hg hf) m hm

theorem strict_all_of_rank_one (e2 : Rank.TwoRows) (nodes : Nodes.Inputs)
    (hc : Solo.Center) (hs : Solo.Size) (hg : Solo.Gap) (hf : Solo.Flat)
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ G Ω, CertifiedMfoldRightAnglePatch m G Ω ∧ (5 ≤ m → 1/4 < Ω) :=
  strict_all_of_rows e2 nodes (Solo.scalar hc hs hg hf) m hm

#check strict_ge_four
#check strict_ge_three_of_scalar
#check strict_all_of_rank_one
#check Solo.three
#check Solo.dne
#check Solo.diagonal
#check Solo.moment_eq
#check Solo.coeff_eq
#check Solo.error_eq
#check Solo.combine
#check Solo.scalar
#print Rank.TwoRows
#print Nodes.Inputs
#print Solo.Center
#print LongArc.Exterior
#print Solo.Size
#print Solo.Gap
#print Solo.Flat
#print Solo.Bound
#print Solo.ratio
#print Solo.u
#print Solo.v
#print Solo.proxy
#print Solo.moment
#print Solo.exchange
#print Solo.smooth
#print Solo.q
#print Solo.flat
#print axioms strict_ge_four
#print axioms strict_ge_three_of_scalar
#print axioms strict_all_of_rank_one
#print axioms Solo.three

end VortexM2
