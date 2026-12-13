import VerifiedTalmud.Catalog

namespace Talmud.CreditorExchange
open Catalog

/- SOURCE: Bava Kamma 7b:4–7.
MODELING: Use the comparison proposed by Rav Aha bar Yaakov for creditors. The counts are quantities covering one debt at current and higher future prices. Treat the applicable count as a ceiling. Entitled grade means intermediate land, the alternative inferior land. -/

def permitted (p : Person) (presentUnits : Nat) (futureUnits : Nat) (requested : Nat) (entitledGrade : Prop) := p=«rav-aha-b-yaakov» ∧ ((entitledGrade ∧ requested≤presentUnits) ∨ (¬entitledGrade ∧ requested≤futureUnits))

theorem priceInterval (presentUnits : Nat) (futureUnits : Nat) (requested : Nat) : futureUnits≤presentUnits → (permitted «rav-aha-b-yaakov» presentUnits futureUnits requested True ∧ ¬permitted «rav-aha-b-yaakov» presentUnits futureUnits requested False ↔ futureUnits<requested ∧ requested≤presentUnits) := by
  unfold permitted at *
  grind

theorem smallestDifference (presentUnits : Nat) (futureUnits : Nat) : (permitted «rav-aha-b-yaakov» presentUnits futureUnits (futureUnits+1) True ∧ ¬permitted «rav-aha-b-yaakov» presentUnits futureUnits (futureUnits+1) False) ↔ futureUnits<presentUnits := by
  unfold permitted at *
  grind

end Talmud.CreditorExchange
