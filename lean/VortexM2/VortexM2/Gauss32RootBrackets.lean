import VortexM2.Gauss32Legendre

open Set Finset
namespace VortexM2

def gauss32DyadicNumerators : List ℕ := [465529783040546273848221287966666350, 2448074453895343587103981731041598381, 5995391536819192945614503942680701159, 11075157276038884141757328436456542014, 17640041257777538140115231156838666764, 25628772467015078829653074735114268826, 34966770174317537382485444620619815670, 45566851269402538043858394456211116901, 57330047198283154795742459186310367467, 70146528985160090033598943884985183990, 83896633058735644854792584371695221234, 98451978687023973120782764921707447920, 113676666714816253312402362017604047731, 129428548459756617731165815721173917901, 145560552939916790725065756918621056089, 161922060050144732307084132936117697917, 178360306870793731156290474495650513538, 194721813981021672738308850513147155366, 210853818461181845732208791710594293554, 226605700206122210150972245414164163724, 241830388233914490342591842510060763535, 256385733862202818608582023060072990221, 270135837935778373429775663546783027465, 282952319722655308667632148245457843988, 294715515651535925419516212975557094554, 305315596746620926080889162811148395785, 314653594453923384633721532696653942629, 322642325663160925323259376274929544691, 329207209644899579321617278995311669441, 334286975384119270517760103489087510296, 337834292467043119876270625700726613074, 339816837137897917189526386143801545105]

def gauss32Bracket (i : Fin 32) (b : ℕ) : ℚ :=
  ((gauss32DyadicNumerators.getD i.val 0 + b : ℕ):ℚ)/(2^128:ℚ)

def gauss32RatEval (x : ℚ) : ℚ :=
  (Finset.range 33).sum (fun i => gauss32Coeffs i*x^i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem gauss32_bracket_sign_rat (i : Fin 32) :
    gauss32RatEval (gauss32Bracket i 0)*gauss32RatEval (gauss32Bracket i 1)<0 := by
  fin_cases i <;> decide +kernel

theorem gauss32_bracket_inside_rat (i : Fin 32) :
    0 < gauss32Bracket i 0 ∧ gauss32Bracket i 0 < gauss32Bracket i 1 ∧
    gauss32Bracket i 1 < 1 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem gauss32_brackets_disjoint_rat : ∀ i j : Fin 32, i < j →
    gauss32Bracket i 1 < gauss32Bracket j 0 := by decide +kernel

theorem gauss32RatEval_cast (x : ℚ) :
    (gauss32RatEval x:ℝ)=gauss32Legendre (x:ℝ) := by
  unfold gauss32RatEval gauss32Legendre
  push_cast
  rfl

theorem gauss32Legendre_continuous : Continuous gauss32Legendre := by
  unfold gauss32Legendre
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_id.pow i)

theorem gauss32_bracket_has_root (i : Fin 32) :
    ∃ x∈Ioo (gauss32Bracket i 0:ℝ) (gauss32Bracket i 1:ℝ), gauss32Legendre x=0 := by
  let a := (gauss32Bracket i 0:ℝ)
  let b := (gauss32Bracket i 1:ℝ)
  have hab : a<b := by
    dsimp only [a,b]
    exact_mod_cast (gauss32_bracket_inside_rat i).2.1
  have hp := gauss32_bracket_sign_rat i
  have hp' : gauss32Legendre a * gauss32Legendre b < 0 := by
    rw [← gauss32RatEval_cast,← gauss32RatEval_cast]
    exact_mod_cast hp
  have h₁ : gauss32Legendre a ≠ 0 := left_ne_zero_of_mul hp'.ne
  have h₂ : gauss32Legendre b ≠ 0 := right_ne_zero_of_mul hp'.ne
  have hb : (0:ℝ)∈gauss32Legendre '' Icc a b := by
    rcases mul_neg_iff.mp hp' with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact intermediate_value_Icc' hab.le gauss32Legendre_continuous.continuousOn ⟨hb.le,ha.le⟩
    · exact intermediate_value_Icc hab.le gauss32Legendre_continuous.continuousOn ⟨ha.le,hb.le⟩
  obtain ⟨x,hx,hp⟩ := hb
  refine ⟨x,⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,hp⟩
  · intro h
    apply h₁
    change gauss32Legendre (gauss32Bracket i 0 : ℝ) = 0
    rwa [h]
  · intro h
    apply h₂
    change gauss32Legendre (gauss32Bracket i 1 : ℝ) = 0
    rwa [←h]

#print axioms gauss32_bracket_has_root
end VortexM2
