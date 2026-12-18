import VortexM2.ElmFinish

open Filter Set
namespace VortexM2.Oak
noncomputable section
open Sector
open Primitive (rad)
open Graded (place table)
open Clover (chord vertex Witness Packet response)
open Aspen (Profile)
open Clover (Track ray pieceAt ceiling)
open Lime (start budget)
open Elm (late main)
open Complex (I)
open Wall (Poly)
open Frond (Block Exact position field speed lift)
open Sap (knot terms)
open scoped ComplexConjugate
variable {d s t a b c r L M x y p z₀ h e R : ℝ} {m k n j i : ℕ} {F G P : ℝ → ℝ}
variable {A : Wall.Poly} {Z X W U z u V T B Y : ℂ}

variable {ε : ℝ}

def loss (a b ε : ℝ) := ε*(1025/1024)*(Real.log b-Real.log a)

def Local (F G : ℝ → ℝ) (a b ε : ℝ) :=
  ∀ x ∈ Icc a b, ∃ v, HasDerivAt G v x ∧ x*|F x-v| ≤ ε

theorem log_weight (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ a+a/1024) :
    (b-a)/a ≤ 1025/1024*(Real.log b-Real.log a) := by
  have hp := ha.trans_le hab
  have hh := Real.log_le_sub_one_of_pos (div_pos ha hp)
  rw [Real.log_div ha.ne' hp.ne'] at hh
  have hu : (b-a)/b ≤ Real.log b-Real.log a := by
    rw [sub_div,div_self hp.ne']
    linarith only [hh]
  have he : b/a ≤ 1025/1024 := (div_le_iff₀ ha).mpr (by linarith only [hb])
  rw [show (b-a)/a = b/a*((b-a)/b) by field_simp;ring]
  exact mul_le_mul he hu (div_nonneg (sub_nonneg.mpr hab) hp.le) (by norm_num)

theorem short (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ a+a/1024)
    (he : 0 ≤ ε) (hh : Local F G a b ε) :
    Track F a b (G b-G a) (loss a b ε) := by
  have ht : Track F a b (G b-G a) (ε/a*(b-a)) := by
    apply Track.step G hab
    intro x hx
    obtain ⟨v,hv,hu⟩ := hh x hx
    refine ⟨v,hv,(le_div_iff₀ ha).mpr ?_⟩
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hx.1 (abs_nonneg _)).trans hu
  apply ht.round
  rw [sub_self,abs_zero,add_zero,loss,mul_assoc,div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (log_weight ha hab hb) he

theorem many (n : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : b-a ≤ n*(a/1024))
    (he : 0 ≤ ε) (hh : Local F G a b ε) :
    Track F a b (G b-G a) (loss a b ε) := by
  induction n generalizing a with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hb
    exact short ha hab (by linarith only [hb,ha]) he hh
  | succ n ih =>
    let c := a+a/1024
    rcases le_or_gt b c with hl|hl
    · exact short ha hab hl he hh
    have hc : a ≤ c := le_add_of_nonneg_right (by positivity)
    have hs : b-c ≤ n*(c/1024) := by
      rw [Nat.cast_succ] at hb
      refine le_trans (b:=(n:ℝ)*(a/1024)) ?_
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc (by norm_num))
          (Nat.cast_nonneg _))
      unfold c
      linarith only [hb]
    have ht := short ha hc le_rfl he (show Local F G a c ε from
      fun x hx => hh x (Icc_subset_Icc le_rfl hl.le hx))
    have hu := ih (ha.trans_le hc) hl.le hs (fun x hx => hh x (Icc_subset_Icc hc le_rfl hx))
    have hv := Track.join hc hl.le ht hu
    rw [show G c-G a+(G b-G c) = G b-G a by ring,
      show loss a c ε+loss c b ε = loss a b ε by unfold loss;ring] at hv
    exact hv

theorem weighted (ha : 0 < a) (hab : a ≤ b) (he : 0 ≤ ε) (hh : Local F G a b ε) :
    Track F a b (G b-G a) (loss a b ε) := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/(a/1024))
  exact many n ha hab ((div_lt_iff₀ (by positivity)).mp hn).le he hh

end
end VortexM2.Oak
