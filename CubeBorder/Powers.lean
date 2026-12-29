module

public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# A strict comparison of two sums of powers

For two disjoint pairs of distinct nonnegative integers, there is
at most one positive integer exponent at which their power sums agree.
The argument needs only differences of consecutive powers.
-/

public section

namespace CubeBorder

/-- Bounds for the next difference, scaled to keep the arithmetic integral. -/
theorem sandwich {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (t : ℕ) :
    ((t : ℤ) + 1) * x * (y^t - x^t) ≤ (t : ℤ) * (y^(t+1) - x^(t+1)) ∧
    (t : ℤ) * (y^(t+1) - x^(t+1)) ≤ ((t : ℤ) + 1) * y * (y^t - x^t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hy' : 0 ≤ ((t : ℤ) + 1) * y^t * (y - x)^2 := by positivity
    have hx' : 0 ≤ ((t : ℤ) + 1) * x^t * (y - x)^2 := by positivity
    rcases ih with ⟨hl, hu⟩
    simp only [Nat.cast_succ, pow_succ] at hl hu ⊢
    constructor
    · linear_combination x * hl + hy'
    · linear_combination y * hu + hx'

private theorem next_gap {a b c d : ℤ} {t : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a < c) (hcd : c < d)
    (ht : 0 < t) (h : c^t - a^t ≤ b^t - d^t) :
    c^(t+1) - a^(t+1) < b^(t+1) - d^(t+1) := by
  have hc := ha.trans hac.le
  have hd := hc.trans hcd.le
  have hpos : 0 < c^t - a^t := sub_pos.mpr (pow_lt_pow_left₀ hac ha ht.ne')
  have ht' : 0 < (t : ℤ) := by exact_mod_cast ht
  have hu := (sandwich ha hc t).2
  have hl := (sandwich hd hb t).1
  apply (mul_lt_mul_iff_right₀ ht').mp
  refine hu.trans_lt (lt_of_lt_of_le ?_ hl)
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left hcd (show 0 < (t : ℤ) + 1 by positivity)) hpos)
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem larger_gap {a b c d : ℤ} {k m : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a < c) (hcd : c < d)
    (hk : 0 < k) (hkm : k < m) (h : a^k + b^k = c^k + d^k) :
    c^m + d^m < a^m + b^m := by
  suffices c^m - a^m < b^m - d^m by linarith
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ m from hkm)
  clear hkm
  induction r with
  | zero => exact next_gap ha hb hac hcd hk (by linarith)
  | succ r ih => exact next_gap (t := k+1+r) ha hb hac hcd (by omega) ih.le

/-- Once the two pairs tie they never tie again. -/
theorem separated {a b c d : ℤ} {k m : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hk : 0 < k) (hkm : k < m) (h : a^k + b^k = c^k + d^k) :
    a^m + b^m ≠ c^m + d^m := by
  intro e
  have cases' :
      (a < c ∧ c < d) ∨
      (a < d ∧ d < c) ∨
      (b < c ∧ c < d) ∨
      (b < d ∧ d < c) ∨
      (c < a ∧ a < b) ∨
      (c < b ∧ b < a) ∨
      (d < a ∧ a < b) ∨
      (d < b ∧ b < a) := by omega
  rcases cases' with ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩
  · have h' := larger_gap ha hb u v hk hkm (by linarith)
    linarith
  · have h' := larger_gap ha hb u v hk hkm (by linarith)
    linarith
  · have h' := larger_gap hb ha u v hk hkm (by linarith)
    linarith
  · have h' := larger_gap hb ha u v hk hkm (by linarith)
    linarith
  · have h' := larger_gap hc hd u v hk hkm (by linarith)
    linarith
  · have h' := larger_gap hc hd u v hk hkm (by linarith)
    linarith
  · have h' := larger_gap hd hc u v hk hkm (by linarith)
    linarith
  · have h' := larger_gap hd hc u v hk hkm (by linarith)
    linarith

end CubeBorder
