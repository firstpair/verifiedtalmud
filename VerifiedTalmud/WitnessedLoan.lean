import VerifiedTalmud.Catalog

namespace Talmud.WitnessedLoan
open Catalog
set_option autoImplicit false

def partialClaim (p : Person) (c a : Nat) (w o : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((o ↔ w ∧ 0<a ∧ a<c))

theorem trigger (c a : Nat) (w o : Prop) (h : partialClaim «rabbi-yochanan-b-napacha» c a w o) (q : o) : 2≤c ∧ w ∧ partialClaim «rabbi-yochanan-b-napacha» c (c-a) w True := by
  unfold partialClaim at *
  grind

theorem witnesses (c a : Nat) : (partialClaim «rabbi-yochanan-b-napacha» c a True True ∧ partialClaim «rabbi-yochanan-b-napacha» c a False False) ↔ 0<a ∧ a<c := by
  unfold partialClaim at *
  grind

end Talmud.WitnessedLoan
