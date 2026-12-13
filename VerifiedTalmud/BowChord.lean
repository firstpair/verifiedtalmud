import VerifiedTalmud.Catalog

namespace Talmud.BowChord
open Catalog
set_option autoImplicit false

def together (p : Person) (oneSide : Prop) (thirds : Nat) :=
  p = «rav-huna» ∧ ((oneSide ∧ thirds < 12000) ∨ thirds ≤ 424)

theorem conflict (n : Nat) :
    together «rav-huna» True n ∧ ¬together «rav-huna» False n ↔ 425 ≤ n ∧ n ≤ 11999 := by
  unfold together at *
  grind

theorem merge (a b : Nat) (h : together «rav-huna» False a)
    (k : together «rav-huna» False b) : together «rav-huna» True (a+b) := by
  unfold together at *
  grind

end Talmud.BowChord
