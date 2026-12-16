import VortexM2.PrismTip

open Set MeasureTheory Filter
namespace VortexM2.Prism
noncomputable section

variable {d s t x y r p b a u v z δ ε : ℝ} {m k n : ℕ}
variable {F P C : ℝ → ℝ}

open Sector Exchange
variable {I : Bracket} {q : ℝ → ℝ} {J : ℝ → Bracket} {M A : ℝ}

open Pivot (rowTerm massTerm)

def capped (δ M : ℝ) (I : Bracket) : Bracket :=
  ⟨fun s => if s ≤ δ then -M else I.lo s, fun s => if s ≤ δ then M else I.hi s⟩

/-- Near zero the price only needs the direct kernel, shared by all corrections. -/
def Price (m : ℕ) (F : ℝ → ℝ) (J : ℝ → Bracket) (δ u v r p x z : ℝ) : Prop :=
  ∃ l h y w,
    Table (fun s a b => a ≤ 0 ∧ ∀ d ∈ Ioc u v, |rowTerm m F d (r*d) (p*d) s| ≤ b)
      0 δ l h ∧
    Table (fun s a b => ∀ d ∈ Ioc u v, Load m F (J d) d (r*d) (p*d) x s a b)
      δ Real.pi y w ∧
    h+|x|/128+w ≤ z

theorem Price.full (h : Price m F J δ u v r p x z) (hδ : δ ∈ Icc 0 Real.pi)
    (hM : 0 ≤ M) (hp : δ*M = 1/128) :
    PriceOn m F (fun d => capped δ M (J d)) u v r p x z := by
  obtain ⟨l,j,y,w,ht,hv,he⟩ := h
  let T (s a b : ℝ) := ∀ d ∈ Ioc u v, Load m F (capped δ M (J d)) d (r*d) (p*d) x s a b
  have hh : Table T 0 δ (l-|x| * M*(δ-0)) (j+|x| * M*(δ-0)) := by
    apply ht.inflate (|x| * M)
    intro s hs a b hab d hd
    have hn : a-|x| * M ≤ 0 := sub_nonpos.mpr (hab.1.trans (by positivity))
    have hc := hab.2 d hd
    unfold Load capped
    simp only [if_pos hs.2]
    refine ⟨hn,(abs_sub _ _).trans (add_le_add hc ?_),(abs_sub _ _).trans (add_le_add hc ?_)⟩
    · rw [abs_mul,abs_neg,abs_of_nonneg hM]
    rw [abs_mul,abs_of_nonneg hM]
  have hh' : Table T δ Real.pi y w := by
    have h0 := hv.inflate (T:=T) 0 (by
      intro s hs a b hab d hd
      simp only [sub_zero,add_zero,Load,capped,if_neg hs.1.not_le]
      exact hab d hd)
    simpa only [zero_mul,sub_zero,add_zero] using h0
  refine ⟨_,_,Table.join hδ hh hh',?_⟩
  rw [show |x| * M*(δ-0) = |x|/128 by rw [sub_zero,mul_assoc,mul_comm M,hp];ring]
  exact he

end
end VortexM2.Prism
