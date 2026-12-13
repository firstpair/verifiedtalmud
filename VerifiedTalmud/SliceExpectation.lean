import VerifiedTalmud.Catalog

namespace Talmud.SliceExpectation
open Catalog
set_option autoImplicit false

def blessings (p : Person) (i : Prop) (n b : Nat) := p=«rav-pappa» ∧ ((i ∧ b=1) ∨ (¬i ∧ b=n))

theorem single (i : Prop) (n b : Nat) (h : blessings «rav-pappa» i n b) (k : n>1) : b=1 ↔ i := by
  unfold blessings at *
  grind

theorem difference (n b c : Nat) (x : blessings «rav-pappa» True n b) (y : blessings «rav-pappa» False n c) (_k : n≥1) : c-b=n-1 ∧ (b=c ↔ n=1) := by
  unfold blessings at *
  grind

end Talmud.SliceExpectation
