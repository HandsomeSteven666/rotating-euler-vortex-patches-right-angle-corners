import VortexM2.CrestParams

open Set MeasureTheory
namespace VortexM2.Crest
open Ridge BInt
noncomputable section
variable {d s y t x z a b : ℝ} {F : ℝ → ℝ} {m i j : ℕ}
local notation "P" => (prec:ℝ)

def aligned : List BInt → List ℚ → Bool
  | [], [] => true
  | b::bs, c::cs => enclosesRatCheck b c && aligned bs cs
  | _, _ => false

open QPoly
variable {cs : List ℚ} {bs : List BInt} {u v w : BInt} {n : ℕ}

theorem series_ok (h : aligned bs cs = true) (hw : w.Encloses (2*(2*z-1)))
    (ha : u.Encloses (chebEval n (2*z-1))) (hb : v.Encloses (chebEval (n+1) (2*z-1)))
    (hok : (series w bs u v).2 = true) :
    (series w bs u v).1.Encloses (eval (weightedCheb n cs) z) := by
  induction bs generalizing cs u v n with
  | nil =>
    cases cs with
    | nil => simpa only [series,weightedCheb,eval] using encloses_zero
    | cons c cs => simp [aligned] at h
  | cons b bs ih =>
    cases cs with
    | nil => simp [aligned] at h
    | cons c cs =>
      rw [aligned,Bool.and_eq_true] at h
      simp only [series,Bool.and_eq_true] at hok
      obtain ⟨⟨⟨⟨hm,hs⟩,hc⟩,hd⟩,hnext⟩ := hok
      have hf : ((w.mul v).sub u).Encloses (chebEval (n+2) (2*z-1)) := by
        rw [chebEval]
        exact encloses_sub_of_true (encloses_mul_of_true hw hb hm) ha hs
      have hr := ih h.2 hb hf hnext
      rw [weightedCheb,eval_add,eval_scale,eval_cheb]
      exact encloses_add_of_true (encloses_mul_of_true (encloses_of_ratCheck h.1) ha hc) hr hd

theorem evaluate_ok (hp : Params i) (hc : aligned bs cs = true)
    (he : (evaluate bs i).2 = true) :
    (evaluate bs i).1.Encloses (candidateProfile cs (node i)) := by
  unfold evaluate at he
  simp only [Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨hu,hp'⟩,hz⟩,hs⟩,hm⟩ := he
  have ht := series_ok hc (encloses_mul_of_true encloses_twoB hp.basis hu) (n:=0)
    (by rw [chebEval]; exact encloses_one) (by rw [chebEval]; exact hp.basis) hp'
  rw [eval_weightedCheb] at ht
  simp only [zero_add] at ht
  exact encloses_mul_of_true hp.height
    (encloses_sub_of_true encloses_one (encloses_mul_of_true hp.inner ht hz) hs) hm

end
end VortexM2.Crest
