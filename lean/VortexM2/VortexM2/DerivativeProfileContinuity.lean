import VortexM2.AwayProfileModulus
import VortexM2.GraphFrechetBridge
open Set MeasureTheory Filter
open scoped Topology
namespace VortexM2

noncomputable def nearResidualCap : ℝ :=
  (1/(4*Real.pi))*(15*kernelUyCap+endpointResidualConstant)

theorem residualCorrection_near_bound {G : ℝ → ℝ} {d Y : ℝ} (hG : Measurable G)
    (hd : 0<d) (hdπ : 5*d≤Real.pi) (ht : G d≤2*d) (hY : 0≤Y)
    (h0 : ∀ s∈Ioc 0 Real.pi, 0≤G s) (hcap : ∀ s∈Ioc 0 Real.pi, G s≤Y)
    (hcone : ∀ s∈Ioc 0 Real.pi, G s≤5*s) :
    |d*continuousResidual G d|≤d*nearResidualCap := by
  have hs : d∈Ioc 0 Real.pi := ⟨hd,by linarith [Real.pi_pos]⟩
  have hF := normalized_residual_endpoint_bound hG hd hdπ (h0 d hs) ht hY h0 hcap hcone
  have hL := endpointWeight_ge_one (⟨d,hd.le,hs.2⟩ : PhaseInterval) hd
  have hC : 0≤endpointResidualConstant := by
    unfold endpointResidualConstant farResidualConstant farTaylorConstant nearAngularCap
    have hh : 0≤(∫ x in (0:ℝ)..4, nearWEnvelope x) :=
      intervalIntegral.integral_nonneg (by norm_num) (fun x _ => nearWEnvelope_nonneg x)
    positivity
  have hrec : endpointResidualConstant/endpointWeight d≤endpointResidualConstant := by
    exact div_le_self hC hL
  have hq0 : 0≤G d/d := div_nonneg (h0 d hs) hd.le
  have hq1 : G d/d≤2 := (div_le_iff₀ hd).mpr (by simpa [mul_comm] using ht)
  have hq : |1-(G d/d)^2|≤3 := by
    have hsq := sq_nonneg (G d/d)
    have hs' := pow_le_pow_left₀ hq0 hq1 2
    rw [abs_le]
    constructor <;> nlinarith
  have hmul := mul_le_mul_of_nonneg_left hq (show 0≤5*kernelUyCap by unfold kernelUyCap; positivity)
  rw [continuousResidual,if_neg hd.ne',abs_mul,abs_of_pos hd]
  apply mul_le_mul_of_nonneg_left _ hd.le
  exact hF.trans ((mul_le_mul_of_nonneg_left (add_le_add hmul hrec) (by positivity)).trans_eq (by unfold nearResidualCap; ring))

theorem newCenter_derivative_eval_formula (x h : WeightedBanach) (d : PhaseInterval)
    (hx : ‖x‖≤radius) :
    let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
    (newCenter_derivativeCandidate x hx h).1 d =
      continuousSourceRow G (sourceDirection h) d -
      continuousNormalizedMultiplier G d*h.1 d -
      ((d:ℝ)*continuousResidual G d)*h.1 d := by
  dsimp only
  change (newCenter_principalDerivative x hx h).1 d-
    (weightedMultiply (residualCorrectionMap x hx) h).1 d = _
  rw [newCenter_principalDerivative_apply,weightedMultiply_apply]
  rfl

theorem extended_profiles_close (x y : WeightedBanach) (s : ℝ) (hs : 0≤s) :
    let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
    let H := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv y)
    |H s-G s|≤‖y-x‖*s := by
  have h := extendedPerturbation_abs_le (weightedBanachEquiv (y-x)) hs
  dsimp only
  convert h using 1
  congr 1
  change (clampedCandidate newCoefficients s+s*y.1 (clampPhase s))-
    (clampedCandidate newCoefficients s+s*x.1 (clampPhase s))=
    s*(y.1 (clampPhase s)-x.1 (clampPhase s))
  ring

structure GoodPhaseProfile (G : ℝ → ℝ) (Y : ℝ) : Prop where
  nonnegCap : 0≤Y
  continuous : Continuous G
  nonneg : ∀ s∈Ioc 0 Real.pi, 0≤G s
  cap : ∀ s∈Ioc 0 Real.pi, G s≤Y
  cone : ∀ s∈Ioc 0 Real.pi, G s≤5*s
  slope : Tendsto (fun d => G d/d) (𝓝[>] (0:ℝ)) (𝓝 1)

theorem newCenter_goodProfile (x : WeightedBanach) (hx : ‖x‖≤radius) :
    GoodPhaseProfile (trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)) (5*Real.pi) := by
  let xg := weightedBanachEquiv x
  let G := trialProfile (clampedCandidate newCoefficients) xg
  have hx' : ‖xg.1‖≤1/200000000 := hx
  obtain ⟨hz,hder,hpositive⟩ := clamped_new_center_margin xg hx'
  have hcone (s : ℝ) (hs : s∈Ioc 0 Real.pi) : G s≤5*s := by
    have hU := newCenter_upper_cone hs.1 hs.2
    have hX := (extendedPerturbation_abs_le xg hs.1.le).trans
      (mul_le_mul_of_nonneg_right hx' hs.1.le)
    change clampedCandidate newCoefficients s+extendedPerturbation xg s≤5*s
    linarith [le_abs_self (extendedPerturbation xg s),hs.1]
  have hlim : Tendsto (fun d : ℝ => G d/d) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    rw [hasDerivWithinAt_iff_tendsto_slope] at hder
    have he : Ici (0:ℝ) \ {0} = Ioi 0 := by
      ext d
      simp only [mem_diff,mem_Ici,mem_singleton_iff,mem_Ioi]
      exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2),fun h => ⟨h.le,h.ne'⟩⟩
    rw [he] at hder
    apply hder.congr'
    exact Eventually.of_forall (fun d => by rw [slope_def_field,hz,sub_zero,sub_zero])
  exact ⟨by positivity,(clampedCandidate_continuous newCoefficients).add (extendedPerturbation_continuous xg),
    fun s hs => (hpositive s hs.1 hs.2).le,
    fun s hs => (hcone s hs).trans (mul_le_mul_of_nonneg_left hs.2 (by norm_num)),hcone,hlim⟩

noncomputable def nearDerivativeBase (G : ℝ → ℝ) (d : ℝ) : ℝ :=
  (2/5)*(1/(4*Real.pi))*(15*kernelUyCap*|1-G d/d|+endpointResidualConstant/(endpointWeight d))+
    (1/(4*Real.pi))*(2*multiplierErrorCap/(endpointWeight d))+2*d*nearResidualCap

noncomputable def nearDerivativeSlope : ℝ :=
  (2/5)*(1/(4*Real.pi))*(15*kernelUyCap)+
    (1/(4*Real.pi))*2*(2*coneWeightedUCap+(Real.pi+5*Real.pi^2/2))

noncomputable def awayDerivativeModulus (Y a η : ℝ) : ℝ :=
  normalizedSourceUniformModulus Y η/(4*a^2)+(1/(4*Real.pi))*(uniformKernelShift Y η/a)+
    (1/(4*Real.pi))*(cornerDiagonalUniformModulus Y η/a)

theorem nearDerivativeBase_tendsto_zero {G : ℝ → ℝ}
    (h : Tendsto (fun d => G d/d) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    Tendsto (nearDerivativeBase G) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h0 : Tendsto (fun d : ℝ => d) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h1 : Tendsto (fun d => |1-G d/d|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [sub_self,abs_zero] using ((tendsto_const_nhds (x:=(1:ℝ))).sub h).abs
  have hL := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp endpointWeight_tendsto_atTop
  simpa only [nearDerivativeBase,div_eq_mul_inv,mul_zero,zero_mul,add_zero,Function.comp_apply] using
    ((((h1.const_mul (15*kernelUyCap)).add (hL.const_mul endpointResidualConstant)).const_mul
      ((2/5)*(1/(4*Real.pi)))).add ((hL.const_mul (2*multiplierErrorCap)).const_mul (1/(4*Real.pi)))).add
      ((h0.const_mul 2).mul_const nearResidualCap)

theorem awayDerivativeModulus_tendsto_zero (Y a : ℝ) :
    Tendsto (awayDerivativeModulus Y a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa only [awayDerivativeModulus,zero_div,mul_zero,add_zero] using
    (((normalizedSourceUniformModulus_tendsto_zero Y).div_const (4*a^2)).add
      (((uniformKernelShift_tendsto_zero Y).div_const a).const_mul (1/(4*Real.pi)))).add
      (((cornerDiagonalUniformModulus_tendsto_zero Y).div_const a).const_mul (1/(4*Real.pi)))

theorem abs_derivative_split_difference_le {S G B C R Q v L eS eB eR : ℝ}
    (hv : |v|≤L) (hS : |S-G|≤L*eS) (hB : |B-C|≤eB) (hR : |R-Q|≤eR) :
    |(S-B*v-R*v)-(G-C*v-Q*v)|≤L*(eS+eB+eR) := by
  have hb : |(B-C)*v|≤eB*L := by
    rw [abs_mul]
    exact mul_le_mul hB hv (abs_nonneg _) ((abs_nonneg _).trans hB)
  have hr : |(R-Q)*v|≤eR*L := by
    rw [abs_mul]
    exact mul_le_mul hR hv (abs_nonneg _) ((abs_nonneg _).trans hR)
  rw [show (S-B*v-R*v)-(G-C*v-Q*v)=(S-G)-((B-C)*v+(R-Q)*v) by ring]
  exact (((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans
    (add_le_add hS (add_le_add hb hr))).trans_eq (by ring)

theorem newCenter_derivative_difference_near (x y h : WeightedBanach) (d : PhaseInterval)
    {η : ℝ} (hx : ‖x‖≤radius) (hy : ‖y‖≤radius) (hd : 0<(d:ℝ)) (hdπ : 5*(d:ℝ)≤Real.pi)
    (hη : 0≤η) (hxy : ‖y-x‖≤η)
    (hGd : trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x) d≤2*(d:ℝ))
    (hHd : trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv y) d≤2*(d:ℝ)) :
    let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
    |(newCenter_derivativeCandidate y hy h).1 d-(newCenter_derivativeCandidate x hx h).1 d|≤
      ‖h‖*(nearDerivativeBase G d+nearDerivativeSlope*η) := by
  dsimp only
  let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
  let H := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv y)
  let K := sourceDirection h
  let Y := 5*Real.pi
  let P := (1/(4*Real.pi))*(15*kernelUyCap*(|1-G d/(d:ℝ)|+η)+endpointResidualConstant/endpointWeight d)
  let B := (1/(4*Real.pi))*(2*multiplierErrorCap/(endpointWeight d)+
    2*(2*coneWeightedUCap+(Real.pi+5*Real.pi^2/2))*η)
  have g := newCenter_goodProfile x hx
  have j := newCenter_goodProfile y hy
  have hd' : (d:ℝ)∈Ioc 0 Real.pi := ⟨hd,d.2.2⟩
  have hl (s : ℝ) (hs : s∈Ioc 0 Real.pi) : |H s-G s|≤η*s :=
    (extended_profiles_close x y s hs.1.le).trans (mul_le_mul_of_nonneg_right hxy hs.1.le)
  have hHG := normalizedSourceMass_profile_near_bound (G:=G) j.continuous.measurable hd hdπ hHd
    j.nonneg j.cap j.cone (hl d hd')
  have hGG := normalizedSourceMass_profile_near_bound (G:=G) g.continuous.measurable hd hdπ hGd
    g.nonneg g.cap g.cone (by rw [sub_self,abs_zero]; positivity : |G d-G d|≤η*(d:ℝ))
  have hkm : Measurable K := (extendedPerturbation_continuous (weightedBanachEquiv h)).measurable
  have hkb (s : ℝ) (hs : s∈Ioc 0 Real.pi) : |K s|≤‖h‖*s :=
    extendedPerturbation_abs_le (weightedBanachEquiv h) hs.1.le
  have hSG := sourceRow_norm_le_mass g.continuous.measurable hkm d.2 hd (g.nonneg d hd')
     (norm_nonneg (h:WeightedBanach)) g.nonneg g.cap g.cone hkb
  have hSH := sourceRow_norm_le_mass j.continuous.measurable hkm d.2 hd (j.nonneg d hd')
     (norm_nonneg (h:WeightedBanach)) j.nonneg j.cap j.cone hkb
  have hS : |continuousSourceRow H K d-continuousSourceRow G K d|≤‖h‖*((2/5)*P) := by
    simp only [continuousSourceRow,if_neg hd.ne']
    have hHp := hSH.trans (mul_le_mul_of_nonneg_left hHG (show 0≤‖h‖/5 by positivity))
    have hGp := hSG.trans (mul_le_mul_of_nonneg_left hGG (show 0≤‖h‖/5 by positivity))
    exact ((abs_sub _ _).trans (add_le_add hHp hGp)).trans_eq (by dsimp only [P]; ring)
  have hB : |continuousNormalizedMultiplier H d-continuousNormalizedMultiplier G d|≤B := by
    simp only [continuousNormalizedMultiplier,if_neg hd.ne']
    exact normalizedMultiplier_profiles_near g.continuous.measurable j.continuous.measurable
      g.continuous.continuousOn j.continuous.continuousOn hd hdπ hη hGd hHd g.cap j.cap
        (fun s hs => ⟨g.nonneg s hs,g.cone s hs⟩) (fun s hs => ⟨j.nonneg s hs,j.cone s hs⟩) hl
  have hR : |(d:ℝ)*continuousResidual H d-(d:ℝ)*continuousResidual G d|≤2*(d:ℝ)*nearResidualCap := by
    have hG' := residualCorrection_near_bound g.continuous.measurable hd hdπ hGd g.nonnegCap g.nonneg g.cap g.cone
    have hH' := residualCorrection_near_bound j.continuous.measurable hd hdπ hHd j.nonnegCap j.nonneg j.cap j.cone
    exact ((abs_sub _ _).trans (add_le_add hH' hG')).trans_eq (by ring)
  rw [newCenter_derivative_eval_formula,newCenter_derivative_eval_formula]
  have hv : |h.1 d|≤‖h‖ := by
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm h.1 d
  exact (abs_derivative_split_difference_le hv hS hB hR).trans_eq (by
    dsimp only [P,B,nearDerivativeBase,nearDerivativeSlope]
    ring)

theorem newCenter_derivative_difference_away (x y h : WeightedBanach) (d : PhaseInterval)
    {η a : ℝ} (hx : ‖x‖≤radius) (hy : ‖y‖≤radius) (ha : 0<a) (had : a≤(d:ℝ))
    (hη : 0<η) (hxy : ‖y-x‖≤η) :
    |(newCenter_derivativeCandidate y hy h).1 d-(newCenter_derivativeCandidate x hx h).1 d|≤
      ‖h‖*awayDerivativeModulus (5*Real.pi) a η := by
  let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
  let H := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv y)
  let K := sourceDirection h
  let Y := 5*Real.pi
  have g := newCenter_goodProfile x hx
  have j := newCenter_goodProfile y hy
  have hd : 0<(d:ℝ) := ha.trans_le had
  have hl (s : ℝ) (hs : s∈Ioc 0 Real.pi) : |H s-G s|≤η*s :=
    (extended_profiles_close x y s hs.1.le).trans (mul_le_mul_of_nonneg_right hxy hs.1.le)
  have hkm : Measurable K := (extendedPerturbation_continuous (weightedBanachEquiv h)).measurable
  have hkb (s : ℝ) (hs : s∈Ioc 0 Real.pi) : |K s|≤‖h‖*s :=
    extendedPerturbation_abs_le (weightedBanachEquiv h) hs.1.le
  have hS : |continuousSourceRow H K d-continuousSourceRow G K d|≤‖h‖*(normalizedSourceUniformModulus Y η/(4*a^2)) := by
    simp only [continuousSourceRow,if_neg hd.ne']
    exact positive_profile_difference_source g.continuous.measurable j.continuous.measurable hkm
      ha had d.2.2 (norm_nonneg (h:WeightedBanach)) hη g.nonneg j.nonneg g.cap j.cap g.cone j.cone hl hkb
  have hB : |continuousNormalizedMultiplier H d-continuousNormalizedMultiplier G d|≤
      (1/(4*Real.pi))*(uniformKernelShift Y η/a) := by
    simp only [continuousNormalizedMultiplier,if_neg hd.ne']
    exact positive_profile_difference_multiplier g.continuous.measurable j.continuous.measurable
      ha had d.2.2 hη g.nonneg j.nonneg g.cap j.cap hl
  have hR := positive_profile_difference_residual g.continuous.measurable j.continuous.measurable
      ha had d.2.2 hη g.nonneg j.nonneg g.cap j.cap g.cone j.cone hl
  rw [mul_sub] at hR
  rw [newCenter_derivative_eval_formula,newCenter_derivative_eval_formula]
  have hv : |h.1 d|≤‖h‖ := by
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm h.1 d
  exact abs_derivative_split_difference_le hv hS hB hR

theorem newCenter_derivative_norm_continuity (x : WeightedBanach) (hx : x∈newCenter_domain) :
    ∀ ε>0, ∃ δ>0, ∀ y∈newCenter_domain, ‖y-x‖<δ →
      ‖newCenter_derivativeExtension y-newCenter_derivativeExtension x‖<ε := by
  intro ε hε
  have hx' : ‖x‖≤radius := hx
  let G := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv x)
  have hG := newCenter_goodProfile x hx'
  have hslope := hG.slope.eventually_lt_const (show (1:ℝ)<3/2 by norm_num)
  have hbase := (nearDerivativeBase_tendsto_zero hG.slope).eventually_lt_const (show 0<ε/4 by positivity)
  have hphase : ∀ᶠ d in 𝓝[>] (0:ℝ), d<Real.pi/5 :=
    (eventually_lt_nhds (show (0:ℝ)<Real.pi/5 by positivity)).filter_mono nhdsWithin_le_nhds
  have hnear := (hslope.and hbase).and hphase
  obtain ⟨S,hS,hSh⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear
  obtain ⟨a,ha,haS⟩ := Metric.mem_nhds_iff.mp hS
  have heta0 : Tendsto (fun η : ℝ => η) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hsmall1 := heta0.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)
  have hsmall2 := (by simpa only [mul_zero] using heta0.const_mul nearDerivativeSlope :
    Tendsto (fun η => nearDerivativeSlope*η) (𝓝[>] (0:ℝ)) (𝓝 0)).eventually_lt_const
      (show 0<ε/4 by positivity)
  have hsmall3 := (awayDerivativeModulus_tendsto_zero (5*Real.pi) a).eventually_lt_const
    (show 0<ε/2 by positivity)
  have hηp : ∀ᶠ η in 𝓝[>] (0:ℝ), 0<η := self_mem_nhdsWithin
  obtain ⟨η,hη,⟨hη1,hη2⟩,hη3⟩ := (hηp.and ((hsmall1.and hsmall2).and hsmall3)).exists
  refine ⟨η,hη,?_⟩
  intro y hy hxy
  have hy' : ‖y‖≤radius := hy
  let H := trialProfile (clampedCandidate newCoefficients) (weightedBanachEquiv y)
  have hb : ‖newCenter_derivativeExtension y-newCenter_derivativeExtension x‖≤ε/2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro h
    change ‖((newCenter_derivativeExtension y-newCenter_derivativeExtension x) h).1‖≤_
    apply (ContinuousMap.norm_le _ (mul_nonneg (by positivity) (norm_nonneg h))).mpr
    intro d
    change |(newCenter_derivativeExtension y h).1 d-(newCenter_derivativeExtension x h).1 d|≤_
    rw [newCenter_derivativeExtension,dif_pos hy',newCenter_derivativeExtension,dif_pos hx']
    by_cases hz : (d:ℝ)=0
    · have hd0 : d=zeroPhase := Subtype.ext hz
      subst d
      have h0 (w : WeightedBanach) : w.1 zeroPhase=0 := w.2
      simp only [h0,sub_self,abs_zero]
      positivity
    have hd : 0<(d:ℝ) := lt_of_le_of_ne d.2.1 (Ne.symm hz)
    by_cases hda : (d:ℝ)<a
    · have hdS : (d:ℝ)∈S := haS (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hd] using hda)
      have hnearD := hSh ⟨hdS,hd⟩
      change ((G d/(d:ℝ)<3/2 ∧ nearDerivativeBase G d<ε/4) ∧ (d:ℝ)<Real.pi/5) at hnearD
      have hdπ : 5*(d:ℝ)≤Real.pi := by linarith [hnearD.2]
      have hGd : G d≤2*(d:ℝ) := by
        have hh := (div_lt_iff₀ hd).mp hnearD.1.1
        linarith
      have hl := (extended_profiles_close x y d hd.le).trans (mul_le_mul_of_nonneg_right hxy.le hd.le)
      have hHd : H d≤2*(d:ℝ) := by
        have h1 : H d-G d≤η*(d:ℝ) := (le_abs_self _).trans hl
        have h2 := (div_lt_iff₀ hd).mp hnearD.1.1
        have h3 := mul_lt_mul_of_pos_right hη1 hd
        linarith
      have hh := newCenter_derivative_difference_near x y h d hx' hy' hd hdπ hη.le hxy.le hGd hHd
      have hM : nearDerivativeBase G d+nearDerivativeSlope*η≤ε/2 := by
        linarith [hnearD.1.2,hη2]
      exact (hh.trans (mul_le_mul_of_nonneg_left hM (norm_nonneg h))).trans_eq (by ring)
    · have hh := newCenter_derivative_difference_away x y h d hx' hy' ha (le_of_not_gt hda) hη hxy.le
      exact (hh.trans (mul_le_mul_of_nonneg_left hη3.le (norm_nonneg h))).trans_eq (by ring)
  exact hb.trans_lt (by linarith)

theorem newCenter_frechet_derivative (x : WeightedBanach) (hx : x∈newCenter_domain) :
    HasFDerivWithinAt newCenter_residualExtension (newCenter_derivativeExtension x) newCenter_domain x :=
  newCenter_fderivWithin_of_norm_continuity x hx (newCenter_derivative_norm_continuity x hx)

#print axioms residualCorrection_near_bound
#print axioms newCenter_derivative_difference_near
#print axioms newCenter_derivative_difference_away
#print axioms newCenter_derivative_norm_continuity
#print axioms newCenter_frechet_derivative
end VortexM2
