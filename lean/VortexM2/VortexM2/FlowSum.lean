import VortexM2.FlowStart

open Set MeasureTheory Filter
namespace VortexM2.Flow
open Sector Band
noncomputable section
variable {m : ℕ} {D H s x y z a b J T : ℝ}

variable {n i : ℕ} {r : Slot} {rs : List Slot} {cs : List Chunk}

theorem one (hm : 1 ≤ m) (hi : 0 < i) (hin : i+1 ≤ n)
    (h : ok m n i r = true) :
    (∫ s in (edge n i)..(edge n (i+1)), funCol m s) ≤ unit n*price m n i r := by
  have hn : 0 < n := by omega
  have hv := intervalIntegral.integral_mono_on (apart hn i).le
    (integrable m hn (i := i) (by omega) hin) (continuous_const.intervalIntegrable _ _)
    (fun _ hs => piece hm hi hin h hs)
  apply hv.trans_eq
  rw [intervalIntegral.integral_const,smul_eq_mul,dist,price]
  push_cast
  ring

theorem batch (hm : 1 ≤ m) (hi : 0 < i) (hin : i+rs.length ≤ n)
    (h : valid m n i rs = true) :
    (∫ s in (edge n i)..(edge n (i+rs.length)), funCol m s) ≤ unit n*costs m n i rs := by
  induction rs generalizing i with
  | nil => simp [costs]
  | cons r rs ih =>
    have hn : 0 < n := by omega
    have h1 : i+1 ≤ n := by simp at hin; omega
    rw [valid,Bool.and_eq_true] at h
    have h2 : (i+1)+rs.length ≤ n := by simp at hin; omega
    rw [List.length_cons,show i+(rs.length+1) = i+1+rs.length by omega,
      ← intervalIntegral.integral_add_adjacent_intervals (integrable m hn (by omega) h1)
        (integrable m hn h1 h2),costs,Int.cast_add,mul_add]
    exact add_le_add (one hm hi h1 h.1) (ih (by omega) h2 h.2)

theorem combine (hm : 1 ≤ m) (hi : 0 < i) (hin : i+count cs ≤ n)
    (h : trace m n i cs) :
    (∫ s in (edge n i)..(edge n (i+count cs)), funCol m s) ≤ unit n*totalBill cs := by
  induction cs generalizing i with
  | nil => simp [count,totalBill]
  | cons c cs ih =>
    have hn : 0 < n := by omega
    have he : count (c::cs) = c.count + count cs := by simp [count]
    have hu : totalBill (c::cs) = c.bill + totalBill cs := by simp [totalBill]
    rw [he,← add_assoc] at hin
    have h1 : i+c.count ≤ n := by omega
    rw [trace] at h
    have hv := h.1
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at hv
    have hh := batch hm hi (by rw [hv.2.1]; exact h1 : i+c.rows.length ≤ n) hv.1
    rw [hv.2.1] at hh
    rw [he,← add_assoc,← intervalIntegral.integral_add_adjacent_intervals
      (integrable m hn (by omega) h1) (integrable m hn h1 hin),hu,Int.cast_add,mul_add]
    apply add_le_add _ (ih (by omega) hin h.2)
    exact hh.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hv.2.2) (upos hn).le)

theorem budget (hm : 1 ≤ m) (hb : totalOK n cs = true) (h : trace m n 1 cs) :
    flux m (Cell.top m) ≤ 2/3 := by
  simp only [totalOK,decide_eq_true_eq] at hb
  have hn : 0 < n := by omega
  have ht : 3*((8:ℝ)*10^6+totalBill cs) ≤ 4*10^6*(n:ℝ)^2 := by exact_mod_cast hb.2
  have he := combine hm one_pos hb.1.le h
  rw [hb.1] at he
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (integrable m hn (i := 0) (j := 1) (by omega) hn) (integrable m hn (i := 1) hn (le_refl n))
  have hh := add_le_add (first hm hn) he
  rw [hi,zero,finish hn,← mul_add] at hh
  have hu : unit n*(8*10^6+(totalBill cs:ℝ)) ≤ 2*Real.pi*(2/3) := by
    rw [unit,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]
  change 1/(2*Real.pi)*(∫ s in (0:ℝ)..Real.pi, funCol m s) ≤ 2/3
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  exact hh.trans hu
#print axioms budget

end
end VortexM2.Flow
