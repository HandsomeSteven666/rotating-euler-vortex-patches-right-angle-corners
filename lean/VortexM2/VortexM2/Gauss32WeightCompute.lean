import VortexM2.Gauss32RationalWeight
import Mathlib.Data.List.GetD

open Polynomial Finset
namespace VortexM2

def productCoeffs32 : List ℚ → List ℚ
  | [] => List.ofFn (fun k : Fin 32 => if k.val=0 then 1 else 0)
  | a::as =>
    let v := productCoeffs32 as
    List.ofFn (fun k : Fin 32 =>
      (if k.val=0 then 0 else v.getD (k.val-1) 0)-a*v.getD k.val 0)

theorem productCoeffs32_sound (as : List ℚ) {k : ℕ} (hk : k<32) :
    (productCoeffs32 as).getD k 0 = ((as.map fun a => (X-C a : ℚ[X])).prod).coeff k := by
  induction as generalizing k with
  | nil =>
    rw [productCoeffs32,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hk),
      List.getElem_ofFn]
    cases k <;> simp [coeff_one]
  | cons a as ih =>
    rw [productCoeffs32,List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hk),
      List.getElem_ofFn, List.map_cons,List.prod_cons,sub_mul,coeff_sub,coeff_C_mul]
    cases k with
    | zero => simp only [Fin.val_mk,if_true,coeff_X_mul_zero]; rw [ih hk]
    | succ k =>
      simp only [Fin.val_mk,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,coeff_X_mul]
      rw [ih (by omega : k<32),ih hk]

def gaussOtherNodesRat (i : Fin 32) : List ℚ :=
  ((List.finRange 32).filter (fun j => j≠i)).map gauss32ApproxNode

def gauss32WeightCompute (i : Fin 32) : ℚ :=
  let cs := productCoeffs32 (gaussOtherNodesRat i)
  ((Finset.range 32).sum (fun k => cs.getD k 0/((k:ℚ)+1))) / gauss32ApproxDen i

#print axioms productCoeffs32_sound

theorem gaussOtherNodesRat_poly (i : Fin 32) :
    ((gaussOtherNodesRat i).map fun a => (X-C a:ℚ[X])).prod =
      ∏ j∈Finset.univ.erase i, (X-C (gauss32ApproxNode j)) := by
  let L := (List.finRange 32).filter (fun j => j≠i)
  have he : L.toFinset = Finset.univ.erase i := by
    ext j
    simp [L]
  rw [←he,List.prod_toFinset _ ((List.nodup_finRange _).filter _)]
  simp only [gaussOtherNodesRat,L,List.map_map,Function.comp_def]

theorem gauss32ApproxBasisRat_formula (i : Fin 32) :
    gauss32ApproxBasisRat i = C ((gauss32ApproxDen i)⁻¹) *
      ((gaussOtherNodesRat i).map fun a => (X-C a:ℚ[X])).prod := by
  unfold gauss32ApproxBasisRat gauss32ApproxDen
  rw [gaussOtherNodesRat_poly, Finset.prod_mul_distrib, ←map_prod,Finset.prod_inv_distrib]

theorem gauss32WeightCompute_sound (i : Fin 32) :
    gauss32WeightCompute i=gauss32ApproxWeight i := by
  unfold gauss32WeightCompute gauss32ApproxWeight
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [productCoeffs32_sound _ (Finset.mem_range.mp hk),gauss32ApproxBasisRat_formula,coeff_C_mul]
  ring

theorem gauss32WeightCompute_close (i : Fin 32) :
    |(gauss32WeightCompute i:ℝ)-gauss32Weight i|≤1/10^19 := by
  rw [gauss32WeightCompute_sound]
  exact gauss32ApproxWeight_close i

#print axioms gauss32WeightCompute_close
end VortexM2
