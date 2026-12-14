import VortexM2.GridCochain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Function.Basic

/-! Integer degree of a cubical grid. Labels on the two opposite faces are
0 and 1. The total signed degree is exactly 1 in every dimension. -/
namespace VortexM2.GridProof
variable {ι : Type} [DecidableEq ι]
abbrev Point (ι : Type) := ι → ℕ
def layer (i : ι) (k : ℕ) (x : Point ι) : Point ι := Function.update x i k

@[simp] theorem at_axis (i : ι) (k : ℕ) (x : Point ι) : layer i k x i = k := by simp [layer]
theorem off_axis {i j : ι} (h : j ≠ i) (k : ℕ) (x : Point ι) :
    layer i k x j = x j := Function.update_of_ne h _ _

def cube (N : ℕ) : List ι → Form (Point ι) → ℤ
  | [], w => w [fun _ => 0]
  | i::l, w => ∑ k ∈ Finset.range N, cube N l (prism (layer i k) (layer i (k+1)) w)

theorem cube_sub (N : ℕ) (l : List ι) (u v : Form (Point ι)) :
    cube N l (u-v) = cube N l u - cube N l v := by
  induction l generalizing u v with
  | nil => rfl
  | cons i l ih =>
    simp only [cube,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← ih]
    exact congrArg (cube N l) (funext (prism_sub _ _ _ _))

def Vanish (N : ℕ) (l : List ι) (w : Form (Point ι)) : Prop :=
  ∀ i ∈ l, ∀ c : ℕ, c = 0 ∨ c = N → ∀ t : List (Point ι), (∀ x ∈ t, x i = c) → w t = 0

def ClosedOn (N : ℕ) (l : List ι) : Prop :=
  ∀ w : Form (Point ι), w [] = 0 → Vanish N l w → cube N l (δ w) = 0

theorem descend {N : ℕ} {l : List ι} {i : ι} (hi : i ∉ l) (hc : ClosedOn N l)
    {w : Form (Point ι)} (hs : Vanish N l w) :
    cube N (i::l) (δ w) =
      cube N l (pull (layer i N) w) - cube N l (pull (layer i 0) w) := by
  let F (k : ℕ) := cube N l (pull (layer i k) w)
  rw [cube,← Finset.sum_range_sub F N]
  apply Finset.sum_congr rfl
  intro k _
  let p := layer i k
  let q := layer i (k+1)
  have he : prism p q (δ w) = (pull q w - pull p w) - δ (prism p q w) :=
    funext (stokes p q w)
  have hh : Vanish N l (prism p q w) := by
    intro j hj c hu t ht
    have hne : j ≠ i := fun h => hi (h ▸ hj)
    exact prism_zero t (fun x : Point ι => x j = c)
      (fun x hx => (off_axis hne k x).trans (ht x hx))
      (fun x hx => (off_axis hne _ x).trans (ht x hx)) (hs j hj c hu)
  change cube N l (prism p q (δ w)) = _
  rw [he,cube_sub,cube_sub,hc _ rfl hh,sub_zero]

theorem closedOn (N : ℕ) (l : List ι) (hl : l.Nodup) : ClosedOn N l := by
  induction l with
  | nil =>
    intro w h _
    simp [cube,δ,h]
  | cons i l ih =>
    intro w _ hs
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have he (k : ℕ) (hk : k = 0 ∨ k = N) : pull (layer i k) w = 0 := by
      ext t
      exact hs i (by simp) k hk _ (by simp)
    rw [descend hi (ih hl) (w := w) (fun j hj => hs j (by simp [hj])),
      he N (Or.inr rfl),he 0 (Or.inl rfl),sub_self]

def Faces (N : ℕ) (l : List ι) (a : ι → Point ι → ℤ) : Prop :=
  ∀ i ∈ l, ∀ x, (x i = 0 → a i x = 0) ∧ (x i = N → a i x = 1)

theorem degree {N : ℕ} {l : List ι} (hl : l.Nodup)
    {a : ι → Point ι → ℤ} (ha : Faces N l a) :
    cube N l (volumeForm a l) = 1 := by
  induction l generalizing a with
  | nil => simp [volumeForm,cube]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    let w := headProd (a i) (volumeForm a l)
    have hv : Vanish N l w := by
      intro j hj k hk t ht
      have he : volumeForm a l t = 0 := by
        rcases hk with rfl|rfl
        · exact form_zero hj t 0 (fun x hx => (ha j (by simp [hj]) x).1 (ht x hx))
        · exact form_zero hj t 1 (fun x hx => (ha j (by simp [hj]) x).2 (ht x hx))
      cases t <;> simp [w,headProd,he]
    let b := fun j x => a j (layer i N x)
    have hb : Faces N l b := by
      intro j hj x
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simpa only [b,off_axis hne] using ha j (by simp [hj]) (layer i N x)
    have ht : pull (layer i N) w = volumeForm b l := by
      change _ = volumeForm (fun j x => a j (layer i N x)) l
      rw [← form_pull]
      ext t
      cases t with
      | nil => simp [pull,w,headProd,form_empty]
      | cons x t => simp [pull,w,headProd,(ha i (by simp) (layer i N x)).2 (by simp)]
    have hz : pull (layer i 0) w = 0 := by
      ext t
      cases t with
      | nil => rfl
      | cons x t => simp [pull,w,headProd,(ha i (by simp) (layer i 0 x)).1 (by simp)]
    have zero : cube N l (0 : Form (Point ι)) = 0 := by
      have h0 := cube_sub N l (0 : Form (Point ι)) 0
      simpa only [sub_self] using h0
    change cube N (i::l) (δ w) = _
    rw [descend hi (closedOn N l hl) hv,ht,hz,zero,sub_zero,ih hl hb]

def SmallCell (N : ℕ) (t : List (Point ι)) : Prop :=
  (∀ x ∈ t, ∀ i, x i ≤ N) ∧ (∀ x ∈ t, ∀ y ∈ t, ∀ i, x i ≤ y i + 1)

theorem support (N : ℕ) (l : List ι) (w : Form (Point ι))
    (h : ∀ t, SmallCell N t → w t = 0) : cube N l w = 0 := by
  induction l generalizing w with
  | nil =>
    rw [cube]
    exact h _ (by simp [SmallCell])
  | cons i l ih =>
    rw [cube]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    apply ih
    intro t ht
    let P (y : Point ι) := ∃ x ∈ t, ∃ n : ℕ, (n = k ∨ n = k+1) ∧ y = layer i n x
    apply prism_zero t P (fun x hx => ⟨x,hx,k,Or.inl rfl,rfl⟩)
      (fun x hx => ⟨x,hx,k+1,Or.inr rfl,rfl⟩)
    intro u hu
    apply h
    constructor
    · intro y hy j
      obtain ⟨x,hx,n,hn,rfl⟩ := hu y hy
      by_cases hj : j = i
      · rw [hj,at_axis]; omega
      rw [off_axis hj]; exact ht.1 x hx j
    intro a ha b hb j
    obtain ⟨x,hx,n,hn,rfl⟩ := hu a ha
    obtain ⟨y,hy,r,hr,rfl⟩ := hu b hb
    by_cases hj : j = i
    · rw [hj,at_axis,at_axis]; omega
    rw [off_axis hj,off_axis hj]; exact ht.2 x hx y hy j

theorem mixed {N : ℕ} {l : List ι} (hl : l.Nodup)
    {a : ι → Point ι → ℤ} (ha : Faces N l a) :
    ∃ t, SmallCell N t ∧ ∀ i ∈ l, ¬ ∃ c, ∀ x ∈ t, a i x = c := by
  by_contra hh
  have he := support N l (volumeForm a l) (by
    intro t ht
    by_contra hn
    exact hh ⟨t,ht,fun i hi ⟨c,h⟩ => hn (form_zero hi t c h)⟩)
  rw [degree hl ha] at he
  exact one_ne_zero he

#print axioms degree
#print axioms mixed
end VortexM2.GridProof
