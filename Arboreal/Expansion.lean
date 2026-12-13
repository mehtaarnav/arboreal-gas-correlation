import Mathlib

namespace Arboreal.Expansion

/-!
An exact expansion of an arbitrary sequence of weighted state transitions
into passive factors times active-only transfers. This is the algebraic
identity needed for the unbounded-column reduction. It is independent of
the representation of the state and of any finite certificate.
-/

structure Column (σ : Type*) where
  passive : ℝ
  active : σ → List (σ × ℝ)

def weighted {σ : Type*} : List (σ × ℝ) → (σ → ℝ) → ℝ
  | [], _ => 0
  | (s,w) :: xs, f => w * f s + weighted xs f

theorem weighted_add {σ : Type*} (xs : List (σ × ℝ)) (f g : σ → ℝ) :
    weighted xs (fun s => f s + g s) = weighted xs f + weighted xs g := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih =>
    rcases x with ⟨s,w⟩
    simp only [weighted, ih]
    ring

theorem weighted_scale {σ : Type*} (xs : List (σ × ℝ)) (a : ℝ) (f : σ → ℝ) :
    weighted xs (fun s => a * f s) = a * weighted xs f := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih =>
    rcases x with ⟨s,w⟩
    simp only [weighted, ih]
    ring

theorem weighted_zero {σ : Type*} (xs : List (σ × ℝ)) :
    weighted xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨s,w⟩
    simp [weighted, ih]

def run {σ : Type*} : List (Column σ) → (σ → ℝ) → σ → ℝ
  | [], g, s => g s
  | c :: cs, g, s =>
      c.passive * run cs g s + weighted (c.active s) (run cs g)

def expand {σ : Type*} : List (Column σ) → (σ → ℝ) → List (ℝ × (σ → ℝ))
  | [], g => [(1,g)]
  | c :: cs, g =>
    let xs := expand cs g
    (xs.map fun t => (c.passive * t.1, t.2)) ++
      (xs.map fun t => (t.1, fun s => weighted (c.active s) t.2))

def evalTerms {σ : Type*} : List (ℝ × (σ → ℝ)) → σ → ℝ
  | [], _ => 0
  | (a,f) :: xs, s => a * f s + evalTerms xs s

theorem eval_append {σ : Type*} (xs ys : List (ℝ × (σ → ℝ))) (s : σ) :
    evalTerms (xs ++ ys) s = evalTerms xs s + evalTerms ys s := by
  induction xs with
  | nil => simp [evalTerms]
  | cons x xs ih =>
    rcases x with ⟨a,f⟩
    simp only [List.cons_append, evalTerms, ih]
    ring

theorem eval_passive {σ : Type*} (xs : List (ℝ × (σ → ℝ))) (a : ℝ) (s : σ) :
    evalTerms (xs.map fun t => (a*t.1,t.2)) s = a*evalTerms xs s := by
  induction xs with
  | nil => simp [evalTerms]
  | cons x xs ih =>
    rcases x with ⟨b,f⟩
    simp only [List.map_cons, evalTerms, ih]
    ring

theorem eval_active {σ : Type*} (xs : List (ℝ × (σ → ℝ)))
    (c : Column σ) (s : σ) :
    evalTerms (xs.map fun t => (t.1, fun u => weighted (c.active u) t.2)) s =
      weighted (c.active s) (evalTerms xs) := by
  induction xs with
  | nil => exact (weighted_zero (c.active s)).symm
  | cons x xs ih =>
    rcases x with ⟨a,f⟩
    change a * weighted (c.active s) f +
      evalTerms (xs.map fun t => (t.1, fun u => weighted (c.active u) t.2)) s =
      weighted (c.active s) (fun u => a*f u + evalTerms xs u)
    rw [ih, weighted_add, weighted_scale]

theorem expansion_identity {σ : Type*} (cs : List (Column σ)) (g : σ → ℝ) :
    evalTerms (expand cs g) = run cs g := by
  induction cs with
  | nil =>
    funext s
    simp [expand, evalTerms, run]
  | cons c cs ih =>
    funext s
    simp only [expand, run, eval_append, eval_passive, eval_active]
    rw [ih]

def passiveProduct {σ : Type*} : List (Column σ) → ℝ
  | [] => 1
  | c :: cs => c.passive * passiveProduct cs

theorem passive_mem {σ : Type*} (cs : List (Column σ)) (g : σ → ℝ) :
    (passiveProduct cs,g) ∈ expand cs g := by
  induction cs with
  | nil => simp [passiveProduct, expand]
  | cons c cs ih =>
    simp only [passiveProduct, expand, List.mem_append]
    left
    exact List.mem_map.mpr ⟨(passiveProduct cs,g), ih, rfl⟩

theorem eval_nonnegative {σ : Type*} (xs : List (ℝ × (σ → ℝ))) (s : σ)
    (h : ∀ t ∈ xs, 0 ≤ t.1 * t.2 s) : 0 ≤ evalTerms xs s := by
  induction xs with
  | nil => simp [evalTerms]
  | cons x xs ih =>
    rcases x with ⟨a,f⟩
    have ha := h (a,f) (by simp)
    have ht : ∀ t ∈ xs, 0 ≤ t.1 * t.2 s := by
      intro t hm
      exact h t (by simp [hm])
    exact add_nonneg ha (ih ht)

theorem eval_ge_member {σ : Type*} (xs : List (ℝ × (σ → ℝ))) (s : σ)
    (t : ℝ × (σ → ℝ)) (hm : t ∈ xs)
    (h : ∀ u ∈ xs, 0 ≤ u.1*u.2 s) :
    t.1*t.2 s ≤ evalTerms xs s := by
  induction xs with
  | nil => simp at hm
  | cons x xs ih =>
    rcases x with ⟨a,f⟩
    have ha := h (a,f) (by simp)
    have ht : ∀ u ∈ xs, 0 ≤ u.1*u.2 s := by
      intro u hu
      exact h u (by simp [hu])
    rcases List.mem_cons.mp hm with he | hr
    · subst t
      have htail := eval_nonnegative xs s ht
      simp only [evalTerms]
      linarith
    · have hh := ih hr ht
      simp only [evalTerms]
      linarith

theorem expansion_lower_bound {σ : Type*} (cs : List (Column σ)) (g : σ → ℝ)
    (s : σ) (h : ∀ t ∈ expand cs g, 0 ≤ t.1*t.2 s) :
    passiveProduct cs * g s ≤ run cs g s := by
  have hb := eval_ge_member (expand cs g) s (passiveProduct cs,g)
    (passive_mem cs g) h
  rw [expansion_identity] at hb
  exact hb

end Arboreal.Expansion
