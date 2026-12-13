import VerifiedTalmud.Catalog

namespace Talmud.OathMinimum
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 3:1:1.
MODELING: For an oath not to eat, compare Akiva’s any-quantity rule with a hypothetical ordinary positive minimum. This tests the challenge without assigning the interlocutors a definite minimum. -/

def anyDose (p : Person) (amount : Nat) := p=Person.akiva ∧ amount>0

def threshold (amount : Nat) (ordinary : Nat) := amount≥ordinary

theorem additionalCases (amount : Nat) (ordinary : Nat) : anyDose Person.akiva amount ∧ ¬threshold amount ordinary ↔ 0<amount ∧ amount<ordinary := by
  unfold anyDose threshold at *
  grind

theorem universalAgreement (ordinary : Nat) : ordinary>0 → ((∀ n, anyDose Person.akiva n ↔ threshold n ordinary) ↔ ordinary=1) := by
  intro hpos
  unfold anyDose threshold
  constructor
  · intro h
    specialize h 1
    grind
  · intro h n
    grind

end Talmud.OathMinimum
