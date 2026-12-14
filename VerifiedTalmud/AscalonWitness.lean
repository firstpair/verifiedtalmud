import VerifiedTalmud.Catalog

namespace Talmud.AscalonWitness
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 2:2:6.
MODELING: Treat the exchange as evidence for Shimon's presidency. The earlier report of a resolve is contrasted with his correction of its mode. A conditional intention alone does not prove an appointment. -/

def resolve (p : Person) (promised : Prop) (office : Prop) (spoken : Prop) (intended : Prop) := p=«shimon-b-shetach» ∧ (office → promised) ∧ intended ∧ ¬spoken

def event (promised : Prop) (office : Prop) := office ∧ promised

theorem correctionPreservesOffice (promised : Prop) (office : Prop) (spoken : Prop) (intended : Prop) : event promised office → resolve «shimon-b-shetach» promised office spoken intended → office ∧ ¬spoken := by
  unfold resolve event at *
  grind

theorem conditionalAloneInsufficient (promised : Prop) (spoken : Prop) (intended : Prop) : promised → intended → ¬spoken → ∀ b : Prop, resolve «shimon-b-shetach» promised b spoken intended := by
  unfold resolve at *
  grind

end Talmud.AscalonWitness
