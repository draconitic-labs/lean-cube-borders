module

public import Mathlib.Tactic.Linarith

/-!
# The border of a four-by-four magic square

Number the cells from 0 to 15 in row order. No condition on the
entries is needed for these linear identities.
-/

@[expose] public section

namespace CubeBorder

abbrev Grid := Fin 16 → ℤ

def Magic (a : Grid) : Prop :=
  ∃ s : ℤ,
    a 0 + a 1 + a 2 + a 3 = s ∧
    a 4 + a 5 + a 6 + a 7 = s ∧
    a 8 + a 9 + a 10 + a 11 = s ∧
    a 12 + a 13 + a 14 + a 15 = s ∧
    a 0 + a 4 + a 8 + a 12 = s ∧
    a 1 + a 5 + a 9 + a 13 = s ∧
    a 2 + a 6 + a 10 + a 14 = s ∧
    a 3 + a 7 + a 11 + a 15 = s ∧
    a 0 + a 5 + a 10 + a 15 = s ∧
    a 3 + a 6 + a 9 + a 12 = s

/-- Four equalities on the outside of the square. -/
def Rim (a : Grid) : Prop :=
  a 0 + a 3 = a 13 + a 14 ∧
  a 0 + a 12 = a 7 + a 11 ∧
  a 3 + a 15 = a 4 + a 8 ∧
  a 12 + a 15 = a 1 + a 2

/-- Every unordered pair of corners has another representation.
The last four identities decide whether those representations fit. -/
def Pairs (a : Grid) : Prop :=
  Rim a ∧
  a 0 + a 15 = a 6 + a 9 ∧
  a 3 + a 12 = a 5 + a 10 ∧
  a 1 + a 13 = a 6 + a 10 ∧
  a 2 + a 14 = a 5 + a 9 ∧
  a 4 + a 7 = a 9 + a 10 ∧
  a 5 + a 6 = a 8 + a 11

/-- Only adjacent corner pairs are needed to determine the center.
The first equation also tests the parity of the numerator. -/
def Completion (a : Grid) : Prop :=
  Rim a ∧
  2 * a 10 = (a 1 + a 13) + (a 4 + a 7) - (a 0 + a 15) ∧
  a 5 = a 3 + a 12 - a 10 ∧
  a 6 = a 1 + a 13 - a 10 ∧
  a 9 = a 4 + a 7 - a 10

theorem magic_iff_pairs (a : Grid) : Magic a ↔ Pairs a := by
  constructor
  · rintro ⟨s, r₀, r₁, r₂, r₃, c₀, c₁, c₂, c₃, d, e⟩
    unfold Pairs Rim
    repeat' apply And.intro
    all_goals linarith
  · rintro ⟨⟨h₁, h₂, h₃, h₄⟩, h₅, h₆, h₇, h₈, h₉, h₁₀⟩
    refine ⟨a 0 + a 3 + a 12 + a 15, ?_⟩
    repeat' apply And.intro
    all_goals linarith

theorem magic_iff_completion (a : Grid) : Magic a ↔ Completion a := by
  rw [magic_iff_pairs]
  constructor
  · rintro ⟨h, h₅, h₆, h₇, h₈, h₉, h₁₀⟩
    exact ⟨h, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨⟨h₁, h₂, h₃, h₄⟩, h₅, h₆, h₇, h₈⟩
    exact ⟨⟨h₁, h₂, h₃, h₄⟩, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩

/-- For fixed orientations, the two equations tested by differences
of opposite pairs are necessary and sufficient. -/
theorem magic_iff_differences (a : Grid) : Magic a ↔
    Rim a ∧
    a 0 + a 15 = a 6 + a 9 ∧
    a 3 + a 12 = a 5 + a 10 ∧
    (a 1 - a 2) + (a 13 - a 14) = (a 6 - a 9) + (a 10 - a 5) ∧
    (a 4 - a 8) + (a 7 - a 11) = (a 9 - a 6) + (a 10 - a 5) := by
  rw [magic_iff_pairs]
  constructor
  · rintro ⟨h, h₅, h₆, h₇, h₈, h₉, h₁₀⟩
    exact ⟨h, h₅, h₆, by linarith, by linarith⟩
  · rintro ⟨⟨h₁, h₂, h₃, h₄⟩, h₅, h₆, h₇, h₈⟩
    exact ⟨⟨h₁, h₂, h₃, h₄⟩, h₅, h₆, by linarith, by linarith,
      by linarith, by linarith⟩

end CubeBorder
