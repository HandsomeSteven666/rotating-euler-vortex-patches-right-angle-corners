import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! An integer cochain on ordered lists. The discrete Stokes identity
telescopes on opposite faces. No triangulation or grid is materialized. -/
namespace VortexM2.GridProof

variable {X Y ι : Type}
abbrev Form (X : Type) := List X → ℤ
def pre (x : X) (w : Form X) : Form X := fun l => w (x::l)
def pull (f : X → Y) (w : Form Y) : Form X := fun l => w (l.map f)

def δ (w : Form X) : Form X
  | [] => 0
  | x::l => w l - δ (pre x w) l

def prism (f g : X → Y) (w : Form Y) : Form X
  | [] => 0
  | x::l => w (f x::g x::l.map g) - prism f g (pre (f x) w) l

theorem delta_sub (a b : Form X) (l : List X) : δ (a-b) l = δ a l - δ b l := by
  induction l generalizing a b with
  | nil => simp [δ]
  | cons x l ih =>
    simp only [δ]
    rw [show pre x (a-b) = pre x a - pre x b from rfl,ih,Pi.sub_apply]
    omega

theorem prism_sub (f g : X → Y) (a b : Form Y) (l : List X) :
    prism f g (a-b) l = prism f g a l - prism f g b l := by
  induction l generalizing a b with
  | nil => simp [prism]
  | cons x l ih =>
    simp only [prism]
    rw [show pre (f x) (a-b) = pre (f x) a - pre (f x) b from rfl,
      ih,Pi.sub_apply]
    omega

theorem pre_delta (x : X) (w : Form X) : pre x (δ w) = w - δ (pre x w) := by
  ext l
  exact δ.eq_2 ..

theorem delta_sq (w : Form X) (l : List X) : δ (δ w) l = 0 := by
  induction l generalizing w with
  | nil => rfl
  | cons x l ih => rw [δ,pre_delta,delta_sub,ih]; omega

theorem delta_pull (f : X → Y) (w : Form Y) (l : List X) :
    pull f (δ w) l = δ (pull f w) l := by
  induction l generalizing w with
  | nil => rfl
  | cons x l ih =>
    change δ w (f x::l.map f) = _
    rw [δ,δ]
    exact congrArg (w (l.map f) - ·) (ih (pre (f x) w))

theorem stokes (f g : X → Y) (w : Form Y) (l : List X) :
    prism f g (δ w) l = pull g w l - pull f w l - δ (prism f g w) l := by
  induction l generalizing w with
  | nil => simp [prism,pull,δ]
  | cons x l ih =>
    have hp : pre x (prism f g w) = pull g (pre (g x) (pre (f x) w)) -
        prism f g (pre (f x) w) := by
      ext t
      exact prism.eq_2 ..
    rw [prism,pre_delta,prism_sub,ih,δ.eq_2 (prism f g w),hp,delta_sub,← delta_pull,δ,δ]
    simp only [pull,List.map_cons,pre]
    omega

theorem delta_zero {w : Form X} (l : List X)
    (h : ∀ t : List X, (∀ x ∈ t, x ∈ l) → w t = 0) : δ w l = 0 := by
  induction l generalizing w with
  | nil => rfl
  | cons x l ih =>
    rw [δ,h l (fun y hy => List.mem_cons_of_mem x hy),ih,sub_zero]
    intro t ht
    apply h (x::t)
    exact List.forall_mem_cons.mpr ⟨by simp, fun y hy => List.mem_cons_of_mem x (ht y hy)⟩

theorem prism_zero {f g : X → Y} {w : Form Y} (l : List X) (P : Y → Prop)
    (hf : ∀ x ∈ l, P (f x)) (hg : ∀ x ∈ l, P (g x))
    (h : ∀ t : List Y, (∀ x ∈ t, P x) → w t = 0) : prism f g w l = 0 := by
  induction l generalizing w with
  | nil => rfl
  | cons x l ih =>
    simp only [List.forall_mem_cons] at hf hg
    rw [prism,h,ih hf.2 hg.2,sub_zero]
    · intro t ht
      exact h (f x::t) (List.forall_mem_cons.mpr ⟨hf.1,ht⟩)
    simp only [List.forall_mem_cons,List.forall_mem_map]
    exact ⟨hf.1,hg.1,hg.2⟩

def headProd (a : X → ℤ) (w : Form X) : Form X
  | [] => 0
  | x::l => a x * w (x::l)

def volumeForm (a : ι → X → ℤ) : List ι → Form X
  | [] => fun l => if l.length = 1 then 1 else 0
  | i::l => δ (headProd (a i) (volumeForm a l))

theorem form_empty (a : ι → X → ℤ) (l : List ι) : volumeForm a l [] = 0 := by
  cases l <;> simp [volumeForm,δ]

theorem form_closed (a : ι → X → ℤ) (l : List ι) (t : List X) :
    δ (volumeForm a l) t = 0 := by
  cases l with
  | cons i l => exact delta_sq _ _
  | nil =>
    cases t with
    | nil => rfl
    | cons x t =>
      cases t with
      | nil => simp [δ,volumeForm]
      | cons y t =>
        rw [δ,δ]
        have hz : δ (pre y (pre x (volumeForm a []))) t = 0 := by
          apply delta_zero
          intro u _
          simp [pre,volumeForm]
        rw [hz]
        simp [pre,volumeForm]

theorem form_pull (f : X → Y) (a : ι → Y → ℤ) (l : List ι) :
    pull f (volumeForm a l) = volumeForm (fun i x => a i (f x)) l := by
  induction l with
  | nil => ext t; simp [volumeForm,pull]
  | cons i l ih =>
    ext t
    rw [volumeForm,delta_pull,volumeForm,← ih]
    congr 1
    funext s
    cases s <;> simp [pull,headProd]

theorem delta_const (c : ℤ) (w : Form X) (l : List X) :
    δ (fun t => c * w t) l = c * δ w l := by
  induction l generalizing w with
  | nil => simp [δ]
  | cons x l ih =>
    rw [δ,δ,mul_sub]
    exact congrArg (c * w l - ·) (ih (pre x w))

theorem form_zero {a : ι → X → ℤ} {i : ι} {l : List ι} (hi : i ∈ l)
    (t : List X) (c : ℤ) (h : ∀ x ∈ t, a i x = c) : volumeForm a l t = 0 := by
  induction l generalizing t with
  | nil => simp at hi
  | cons j l ih =>
    rw [volumeForm]
    rcases List.mem_cons.mp hi with rfl|hi
    · have he : δ (headProd (a i) (volumeForm a l) - fun s => c * volumeForm a l s) t = 0 := by
        apply delta_zero
        intro s hs
        cases s with
        | nil => simp [headProd,form_empty]
        | cons x s => simp [headProd,h x (hs x (by simp))]
      rw [delta_sub,delta_const,form_closed,mul_zero,sub_zero] at he
      exact he
    apply delta_zero
    intro s hs
    have hh := ih hi s (fun x hx => h _ (hs x hx))
    cases s <;> simp [headProd,hh]

#print axioms stokes
#print axioms form_zero
end VortexM2.GridProof
