module

public import CubeBorder.Grid
public import CubeBorder.Powers

/-!
# What another power can do

Suppose the kth powers form a magic square. At any other positive
exponent with all row and column sums still equal to s, the two
diagonal sums must have **different absolute deviations** from s.
-/

@[expose] public section

namespace CubeBorder

def layer (r : Grid) (k : ℕ) : Grid := fun i => r i ^ k

def diagonal (a : Grid) : ℤ := a 0 + a 5 + a 10 + a 15
def reverseDiagonal (a : Grid) : ℤ := a 3 + a 6 + a 9 + a 12

/-- The hypothesis uses only the outer rows and the middle columns. -/
def FourLines (a : Grid) (s : ℤ) : Prop :=
  a 0 + a 1 + a 2 + a 3 = s ∧
  a 12 + a 13 + a 14 + a 15 = s ∧
  a 1 + a 5 + a 9 + a 13 = s ∧
  a 2 + a 6 + a 10 + a 14 = s

private theorem no_pair {r : Grid} {k m : ℕ}
    (hr : ∀ i, 0 ≤ r i) (hi : Function.Injective r)
    (hk : 0 < k) (hm : 0 < m) (hne : k ≠ m)
    {a b c d : Fin 16} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h : layer r k a + layer r k b = layer r k c + layer r k d) :
    layer r m a + layer r m b ≠ layer r m c + layer r m d := by
  intro e
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact separated (hr a) (hr b) (hr c) (hr d) (hi.ne hab) (hi.ne hac) (hi.ne had)
      (hi.ne hbc) (hi.ne hbd) (hi.ne hcd) hk h' h e
  · exact separated (hr a) (hr b) (hr c) (hr d) (hi.ne hab) (hi.ne hac) (hi.ne had)
      (hi.ne hbc) (hi.ne hbd) (hi.ne hcd) hm h' e h

theorem unequal_deviations {r : Grid} {k m : ℕ} {s : ℤ}
    (hr : ∀ i, 0 ≤ r i) (hi : Function.Injective r)
    (hk : 0 < k) (hm : 0 < m) (hne : k ≠ m)
    (h : Magic (layer r k)) (hl : FourLines (layer r m) s) :
    |diagonal (layer r m) - s| ≠ |reverseDiagonal (layer r m) - s| := by
  rcases (magic_iff_pairs _).mp h with ⟨⟨h₁, _, _, _⟩, h₂, _⟩
  have f := no_pair hr hi hk hm hne (a := 0) (b := 3) (c := 13) (d := 14)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₁
  have g := no_pair hr hi hk hm hne (a := 0) (b := 15) (c := 6) (d := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h₂
  rcases hl with ⟨l₁, l₂, l₃, l₄⟩
  unfold diagonal reverseDiagonal
  intro he
  rcases abs_eq_abs.mp he with he | he
  · apply g
    linarith
  · apply f
    linarith

theorem unique_exponent {r : Grid} {k m : ℕ}
    (hr : ∀ i, 0 ≤ r i) (hi : Function.Injective r)
    (hk : 0 < k) (hm : 0 < m)
    (h : Magic (layer r k)) (e : Magic (layer r m)) : k = m := by
  by_contra hne
  rcases e with ⟨s, r₀, _, _, r₃, _, c₁, c₂, _, d, e⟩
  apply unequal_deviations hr hi hk hm hne h (s := s) ⟨r₀, r₃, c₁, c₂⟩
  unfold diagonal reverseDiagonal
  rw [d, e]

end CubeBorder
