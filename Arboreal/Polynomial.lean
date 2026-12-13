import Mathlib

namespace Arboreal.Polynomial

/-!
Soundness layer for sparse coefficient lists. A monomial key is arbitrary:
the evaluator may decode it into a product of powers of the positive
activities. The sign theorem needs only positivity of that evaluator.
This layer does not yet prove the encoding or enumeration correspondence.
-/

abbrev Terms := List (Nat × Int)

def badCount : Terms → Nat
  | [] => 0
  | (_,c) :: xs => (if c < 0 then 1 else 0) + badCount xs

def value (w : Nat → ℝ) : Terms → ℝ
  | [] => 0
  | (k,c) :: xs => (c : ℝ) * w k + value w xs

theorem badCount_eq_zero_iff (xs : Terms) :
    badCount xs = 0 ↔ ∀ t ∈ xs, 0 ≤ t.2 := by
  induction xs with
  | nil => simp [badCount]
  | cons t xs ih =>
    rcases t with ⟨k,c⟩
    constructor
    · intro h
      have hc : 0 ≤ c := by
        by_contra! hc
        simp [badCount, hc] at h
      have hz : badCount xs = 0 := by
        simpa [badCount, not_lt.mpr hc] using h
      intro t ht
      rcases List.mem_cons.mp ht with he | hm
      · subst t
        exact hc
      · exact ih.mp hz t hm
    · intro h
      have hc := h (k,c) (by simp)
      have hz : badCount xs = 0 :=
        ih.mpr (fun t ht => h t (List.mem_cons_of_mem _ ht))
      simp [badCount, not_lt.mpr hc, hz]

theorem value_nonnegative (xs : Terms) (w : Nat → ℝ)
    (hw : ∀ k, 0 ≤ w k) (h : ∀ t ∈ xs, 0 ≤ t.2) :
    0 ≤ value w xs := by
  induction xs with
  | nil => simp [value]
  | cons t xs ih =>
    rcases t with ⟨k,c⟩
    have hc : 0 ≤ c := h (k,c) (by simp)
    have hcr : 0 ≤ (c : ℝ) := by exact_mod_cast hc
    have ht : ∀ t ∈ xs, 0 ≤ t.2 := fun t ht => h t (List.mem_cons_of_mem _ ht)
    exact add_nonneg (mul_nonneg hcr (hw k)) (ih ht)

theorem value_ge_member (xs : Terms) (w : Nat → ℝ)
    (hw : ∀ k, 0 ≤ w k) (h : ∀ t ∈ xs, 0 ≤ t.2)
    (k : Nat) (c : Int) (hm : (k,c) ∈ xs) :
    (c : ℝ) * w k ≤ value w xs := by
  induction xs with
  | nil => simp at hm
  | cons t xs ih =>
    rcases t with ⟨j,d⟩
    have hd : 0 ≤ d := h (j,d) (by simp)
    have hdr : 0 ≤ (d : ℝ) := by exact_mod_cast hd
    have hh := mul_nonneg hdr (hw j)
    have ht : ∀ t ∈ xs, 0 ≤ t.2 := fun t ht => h t (List.mem_cons_of_mem _ ht)
    rcases List.mem_cons.mp hm with he | hr
    · cases he
      have htail := value_nonnegative xs w hw ht
      simp only [value]
      linarith
    · have htail := ih ht hr
      simp only [value]
      linarith

theorem certified_nonnegative (xs : Terms) (w : Nat → ℝ)
    (hw : ∀ k, 0 ≤ w k) (h : badCount xs = 0) :
    0 ≤ value w xs :=
  value_nonnegative xs w hw ((badCount_eq_zero_iff xs).mp h)

theorem certified_lower_bound (xs : Terms) (w : Nat → ℝ)
    (hw : ∀ k, 0 ≤ w k) (h : badCount xs = 0)
    (k : Nat) (hm : (k,1) ∈ xs) :
    w k ≤ value w xs := by
  simpa using value_ge_member xs w hw ((badCount_eq_zero_iff xs).mp h) k 1 hm

end Arboreal.Polynomial
