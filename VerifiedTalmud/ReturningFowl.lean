import VerifiedTalmud.Catalog

namespace Talmud.ReturningFowl
open Catalog

/- SOURCE: Beitzah 24a:13–14.
MODELING: Apply Samuel’s return-to-coop qualification in answer to Abaye’s example. Restrict to the proposed decision rule. -/

def simple (captureNeeded : Prop) (exempt : Prop) := captureNeeded → ¬exempt

def qualified (p : Person) (captureNeeded : Prop) (returns : Prop) (exempt : Prop) := p=«shmuel-(amora)» ∧ (captureNeeded ∧ ¬returns → ¬exempt)

theorem exception (captureNeeded : Prop) (returns : Prop) (exempt : Prop) : captureNeeded → exempt → (qualified «shmuel-(amora)» captureNeeded returns exempt ∧ ¬simple captureNeeded exempt ↔ returns) := by
  unfold simple qualified at *
  grind

theorem diagnosticInference (captureNeeded : Prop) (returns : Prop) (exempt : Prop) : qualified «shmuel-(amora)» captureNeeded returns exempt → ¬returns → exempt → ¬captureNeeded := by
  unfold qualified at *
  grind

end Talmud.ReturningFowl
