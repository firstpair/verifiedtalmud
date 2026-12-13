import VerifiedTalmud.Catalog

namespace Talmud.VerseExcerptLength
open Catalog
set_option autoImplicit false

def fit (p : Person) (n : Nat) := p=«rav-zera» ∧ (3≤n ∧ 4≤n)

theorem reject (n : Nat) (h : fit «rav-zera» n) : ¬(n=2 ∨ n=3) := by
  unfold fit at *
  grind

theorem least (n : Nat) : (fit «rav-zera» n ∧ ¬fit «rav-zera» (n-1)) ↔ n=4 := by
  unfold fit at *
  grind

end Talmud.VerseExcerptLength
