import VerifiedTalmud.Catalog

namespace Talmud.RelativesAndRedundancy
open Catalog

/- SOURCE: Kiddushin 67b:8–11.
MODELING: Abba proposes a narrower reading of another. Evaluate the redundancy objection treating a prior ban and prior ineffectiveness as distinct facts. The first reading is transmitted under several names. -/

def narrow (p : Person) (son : Prop) (independentInvalidity : Prop) := p=«rabbi-abba» ∧ son ∧ ¬independentInvalidity

def newBan (son : Prop) (independentBan : Prop) := son ∧ ¬independentBan

def wide (relative : Prop) (independentInvalidity : Prop) := relative ∧ ¬independentInvalidity

theorem additionalScope (son : Prop) (relative : Prop) (independentInvalidity : Prop) : (son → relative) → (¬(wide relative independentInvalidity ↔ narrow «rabbi-abba» son independentInvalidity) ↔ relative ∧ ¬son ∧ ¬independentInvalidity) := by
  unfold narrow wide at *
  grind

theorem banAloneCannotSettleRedundancy (son : Prop) (independentBan : Prop) (independentInvalidity : Prop) : narrow «rabbi-abba» son independentInvalidity ∧ ¬newBan son independentBan ↔ son ∧ independentBan ∧ ¬independentInvalidity := by
  unfold narrow newBan at *
  grind

end Talmud.RelativesAndRedundancy
