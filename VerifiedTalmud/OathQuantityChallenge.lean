import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 19b:14. Akiva treats any eating after the oath as sufficient. His challengers appeal to the ordinary minimum.
MODEL: Compare positive integral amounts to an unspecified larger unit. Preserve the special oath context.
-/
namespace Talmud.OathQuantityChallenge
open Catalog

def test (v : Person) (ordinary : Prop) (unit eaten : Nat) := v=«rabbi-akiva» ∧ eaten>0 ∧ (ordinary → unit≤eaten)

theorem criterion (u e : Nat) :
    test «rabbi-akiva» False u e ∧ ¬test «rabbi-akiva» True u e ↔ 0<e ∧ e<u := by
  simp [test] at * <;> grind

theorem boundary (u : Nat) :
    (∀ e, test «rabbi-akiva» False u e ↔ test «rabbi-akiva» True u e) ↔ u≤1 := by
  constructor
  · intro h
    have := h 1
    simp [test] at this <;> omega
  · intro h e
    simp [test] <;> grind

end Talmud.OathQuantityChallenge
