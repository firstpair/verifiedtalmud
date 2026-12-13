import VerifiedTalmud.Catalog

namespace Talmud.MercyReadings
open Catalog

/- SOURCE: Pesachim 87b:13.
MODELING: Elazar’s mention and Yose bar Hanina’s reading of the continuation as pardon give distinct sufficient routes to remembered mercy. -/

def first (p : Person) (mention : Prop) (remembered : Prop) := p=«rabbi-elazar-b-pedat» ∧ (mention → remembered)

def nextProof (p : Person) (pardon : Prop) (remembered : Prop) := p=«rabbi-yose-b-chanina» ∧ (pardon → remembered)

theorem combinedTestimony (mention : Prop) (pardon : Prop) (remembered : Prop) : first «rabbi-elazar-b-pedat» mention remembered ∧ nextProof «rabbi-yose-b-chanina» pardon remembered ↔ (¬remembered → ¬mention ∧ ¬pardon) := by
  unfold first nextProof at *
  grind

theorem distinctEvidence (mention : Prop) (pardon : Prop) (remembered : Prop) : ¬remembered → ((first «rabbi-elazar-b-pedat» mention remembered ↔ ¬nextProof «rabbi-yose-b-chanina» pardon remembered) ↔ (mention ↔ ¬pardon)) := by
  unfold first nextProof at *
  grind

end Talmud.MercyReadings
