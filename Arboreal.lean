import Mathlib
import Arboreal.FiniteCertificate
import Arboreal.Expansion
import Arboreal.Graph
import Arboreal.Polynomial

/-!
Algebraic, block-count, active-column budget and width-two recurrence layers.
The graph correspondence and width-four/five coefficient check remain open.
-/

namespace Arboreal

theorem covariance_numerator (A B C D x y : ℝ) :
    x * y * D * (A + x * B + y * C + x * y * D) -
      (x * (B + y * D)) * (y * (C + x * D)) =
        x * y * (A * D - B * C) := by
  ring

theorem negative_covariance_of_bound (A B C D x y Z L : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hZ : Z ≠ 0)
    (hL : 0 < L) (hbound : L ≤ B * C - A * D) :
    x * y * (A * D - B * C) / Z ^ 2 < 0 := by
  have hR : 0 < B * C - A * D := lt_of_lt_of_le hL hbound
  have hneg : A * D - B * C < 0 := by linarith
  have hnum : x * y * (A * D - B * C) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hx hy) hneg
  have hden : 0 < Z ^ 2 := by positivity
  exact div_neg_of_neg_of_pos hnum hden


/-! ## Combinatorial budget layer

A legal attachment meets distinct blocks of a connectivity partition.
Merging k touched blocks loses k-1 blocks for k>0, and zero for k=0.
Here the list model proves the exact cardinality change. The remaining
graph-theoretic obligation is that the blocks represent forest connectivity.
-/

namespace Transfer

def hits {α : Type*} (p : α → Bool) (blocks : List α) : Nat :=
  (blocks.filter p).length

def loss (k : Nat) : Nat := k - 1

def mergeBlocks {α : Type*} (p : α → Bool) (merged : α)
    (blocks : List α) : List α :=
  if hits p blocks = 0 then blocks
  else merged :: blocks.filter (fun a => !(p a))

theorem split_lengths {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun a => !(p a))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [List.filter, h] at * <;> omega

theorem merge_block_count {α : Type*} (p : α → Bool)
    (merged : α) (blocks : List α) :
    (mergeBlocks p merged blocks).length + loss (hits p blocks) =
      blocks.length := by
  have hs := split_lengths p blocks
  by_cases h : hits p blocks = 0
  · simp [mergeBlocks, h, loss]
  · simp only [mergeBlocks, if_neg h, List.length_cons, loss]
    unfold hits at *
    omega

def active (a b : Nat) : Nat := if 2 ≤ a ∨ 2 ≤ b then 1 else 0

theorem active_le_loss (a b : Nat) :
    active a b ≤ loss a + loss b := by
  unfold active loss
  split <;> omega

theorem profile_loss (a b : Nat) :
    a + b - 2 ≤ loss a + loss b := by
  unfold loss
  omega

theorem active_profile_budget (a b : Nat) :
    max (active a b) (a + b - 2) ≤ loss a + loss b :=
  max_le (active_le_loss a b) (profile_loss a b)

def totalLoss : List (Nat × Nat) → Nat
  | [] => 0
  | (a,b) :: xs => loss a + loss b + totalLoss xs

def activeCount : List (Nat × Nat) → Nat
  | [] => 0
  | (a,b) :: xs => active a b + activeCount xs

theorem activeCount_le_totalLoss (xs : List (Nat × Nat)) :
    activeCount xs ≤ totalLoss xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    have h := active_le_loss a b
    simp only [activeCount, totalLoss]
    omega

/-- A sequence of attachment pairs, tracking the sum of partition block counts. -/
inductive LegalTrace : Nat → List (Nat × Nat) → Nat → Prop where
  | nil (k : Nat) : LegalTrace k [] k
  | step (a b k next final : Nat) (xs : List (Nat × Nat))
      (h : k = next + loss a + loss b)
      (rest : LegalTrace next xs final) :
        LegalTrace k ((a,b) :: xs) final

theorem trace_conserves (k : Nat) (xs : List (Nat × Nat)) (final : Nat)
    (h : LegalTrace k xs final) :
    k = final + totalLoss xs := by
  induction h with
  | nil k => simp [totalLoss]
  | step a b k next final xs heq rest ih =>
    simp only [totalLoss]
    omega

theorem finite_active_columns (m final : Nat) (xs : List (Nat × Nat))
    (h : LegalTrace (2*m) xs final) (hf : 2 ≤ final) :
    activeCount xs ≤ 2*m-2 := by
  have he := trace_conserves _ _ _ h
  have ha := activeCount_le_totalLoss xs
  omega

end Transfer

/-! ## Exact width-two model

Every column of a two-row bipartite forest chooses zero, one, or two
edges. There can be at most one double attachment: two double
attachments form a four-cycle, and any cycle in a two-row simple
bipartite graph must use exactly two left vertices.
The following recurrence counts zero-double and exactly-one-double
configurations of the ordinary columns.
-/

namespace WidthTwo

def noDouble : List (ℝ × ℝ) → ℝ
  | [] => 1
  | (u,v) :: xs => (1+u+v) * noDouble xs

def oneDouble : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (u,v) :: xs => (1+u+v) * oneDouble xs + u*v*noDouble xs

theorem noDouble_pos (xs : List (ℝ × ℝ))
    (h : ∀ c ∈ xs, 0 < c.1 ∧ 0 < c.2) : 0 < noDouble xs := by
  induction xs with
  | nil => norm_num [noDouble]
  | cons c xs ih =>
    rcases c with ⟨u,v⟩
    have huv := h (u,v) (by simp)
    have ht : ∀ c ∈ xs, 0 < c.1 ∧ 0 < c.2 := by
      intro c hc
      exact h c (by simp [hc])
    have hp := ih ht
    simp only [noDouble]
    exact mul_pos (by linarith [huv.1, huv.2]) hp

def A (p q P Q : ℝ) := (1+p)*(1+q)*(P+Q)
def B (p q P Q : ℝ) := (1+p)*(P+Q+q*P)
def C (p q P Q : ℝ) := (1+q)*(P+Q+p*P)
def D (p q P Q : ℝ) := P+Q+(p+q)*P

theorem exact_rayleigh (p q P Q : ℝ) :
    B p q P Q * C p q P Q - A p q P Q * D p q P Q =
      (1+p)*(1+q)*p*q*P^2 := by
  unfold A B C D
  ring

theorem rayleigh_pos (p q : ℝ) (xs : List (ℝ × ℝ))
    (hp : 0 < p) (hq : 0 < q)
    (h : ∀ c ∈ xs, 0 < c.1 ∧ 0 < c.2) :
    0 < B p q (noDouble xs) (oneDouble xs) *
      C p q (noDouble xs) (oneDouble xs) -
      A p q (noDouble xs) (oneDouble xs) *
      D p q (noDouble xs) (oneDouble xs) := by
  rw [exact_rayleigh]
  have hP := noDouble_pos xs h
  positivity

theorem negative_covariance (p q x y Z : ℝ) (xs : List (ℝ × ℝ))
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hZ : Z ≠ 0) (h : ∀ c ∈ xs, 0 < c.1 ∧ 0 < c.2) :
    x*y*(A p q (noDouble xs) (oneDouble xs) *
      D p q (noDouble xs) (oneDouble xs) -
      B p q (noDouble xs) (oneDouble xs) *
      C p q (noDouble xs) (oneDouble xs))/Z^2 < 0 := by
  have hR := rayleigh_pos p q xs hp hq h
  apply negative_covariance_of_bound _ _ _ _ x y Z _ hx hy hZ hR
  exact le_rfl

end WidthTwo

end Arboreal
