import VerifiedTalmud.Catalog

namespace Talmud.JudicialInitiative
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 3:8:7.
MODELING: Compare Huna's criticism of proposing a lone witness with his supplying an overlooked argument. Initiated means a judicial proposal on the witness issue, party an independent proposal. -/

def witness (p : Person) (initiated : Prop) (party : Prop) := p=«rav-huna» ∧ party ∧ ¬initiated

def help (known : Prop) (unaware : Prop) := known ∧ unaware

theorem differentInterventions (initiated : Prop) (party : Prop) (known : Prop) (unaware : Prop) : party → known → unaware → (witness «rav-huna» initiated party ∧ help known unaware ↔ ¬initiated) := by
  unfold witness help at *
  grind

theorem missingAuthority (party : Prop) (known : Prop) (unaware : Prop) : help known unaware → ¬party → ∀ b : Prop, ¬witness «rav-huna» b party := by
  unfold witness help at *
  grind

end Talmud.JudicialInitiative
