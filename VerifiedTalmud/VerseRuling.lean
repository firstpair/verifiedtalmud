import VerifiedTalmud.Catalog

namespace Talmud.VerseRuling
open Catalog
set_option autoImplicit false

/- Use the reported consecutive cutoffs as monotone word-count rules. -/
def unruled (p : Person) (words : Nat) := p = «rabbi-yitzhak» ∧ words ≤ 2

theorem decisive (words : Nat) :
    (words ≤ 3 ∧ ¬unruled «rabbi-yitzhak» words) ↔ words = 3 := by
  simp [unruled]
  omega

theorem sample (lengths : Nat → Prop) :
    (∀ n, lengths n → (unruled «rabbi-yitzhak» n ↔ n ≤ 3)) ↔ ¬lengths 3 := by
  constructor
  · intro h h3
    have := (h 3 h3).mpr (by decide)
    simp [unruled] at this
  · intro h n hn
    have : n ≠ 3 := fun e => h (e ▸ hn)
    simp [unruled]
    omega

theorem over_limit (n : Nat) (h : 4 ≤ n) :
    ¬unruled «rabbi-yitzhak» n ∧ ¬n ≤ 3 := by
  simp [unruled]
  omega

end Talmud.VerseRuling
