module

public import Mathlib.Tactic.Linarith

/-!
# Two pair identities in a three-by-three semi-magic square

The six row and column sums agree exactly when the two identities
and the formulas for the missing entries hold. The diagonals are free.
-/

@[expose] public section

namespace CubeBorder

theorem three_iff (a b c d e f g h i : ℤ) :
    (∃ s, a+b+c = s ∧ d+e+f = s ∧ g+h+i = s ∧
      a+d+g = s ∧ b+e+h = s ∧ c+f+i = s) ↔
    (a+c = e+h ∧ b+c = d+g ∧ f = h+g-c ∧ i = e+d-c) := by
  constructor
  · rintro ⟨s, r₁, r₂, r₃, c₁, c₂, c₃⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨a+b+c, rfl, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end CubeBorder
