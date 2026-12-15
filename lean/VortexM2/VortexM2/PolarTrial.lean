import VortexM2.PolarSite

open Set MeasureTheory Filter
namespace VortexM2.Polar
noncomputable section
open Fine (scale scale_pos)
variable {d s y t x z u a b v r p : ℝ} {F : ℝ → ℝ} {m : ℕ}
open LogFit (oddSum)
variable {k n a' b' : ℕ}
variable {A X : ℤ}
open Bridge (R rp)
open Primitive (logAnti plane)
variable {q h w : ℝ} {P U Q H V : ℤ}
open LogFit (Block count input)
open PlaneFit (site)
variable {i : Fin 32} {j : ℕ} {c e : List ℕ} {b₀ : Block}

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
theorem last_far :
    (∑ i : Fin 32, piece FastQ.c2 FastQ.edges2 61 .far 56 i) =
      -364903962859828818504964909847682824562354732673765463618871323726375234819699344010991967941123700675777013858395536082148267777131141651761971280225359453013910556080875940325825701349030648942671791452541611389491261835814925802234970155569896812248029049024410138413872973067654588075294151033568209052826557882684782262033389724512181854733689879480122411307693957938476735891717542441334951944677047740808093129539916781006009370541031424 := by decide +kernel

end
end VortexM2.Polar
