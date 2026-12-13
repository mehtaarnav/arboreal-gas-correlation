import Mathlib

/-!
Algebraic layer only. This does not formalize the graph-to-polynomial
reduction or verify the C++ coefficient certificate.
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

end Arboreal
