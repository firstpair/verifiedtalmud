import VerifiedTalmud.Catalog

namespace Talmud.LenientMourning
open Catalog

/- SOURCE: Moed Katan 18a:1.
MODELING: Samuel’s principle limited to mourning. Compare the additional festival attribution with what this principle alone entails. -/

def principle (p : Person) (mourning : Prop) (lenient : Prop) (follows : Prop) := p=«shmuel-(amora)» ∧ (mourning → lenient → follows)

theorem failureTest (mourning : Prop) (lenient : Prop) (follows : Prop) : lenient → ¬follows → (principle «shmuel-(amora)» mourning lenient follows ↔ ¬mourning) := by
  unfold principle at *
  grind

theorem scopeGap (mourning : Prop) : ¬mourning → principle «shmuel-(amora)» mourning True True ∧ principle «shmuel-(amora)» mourning True False := by
  unfold principle at *
  grind

end Talmud.LenientMourning
