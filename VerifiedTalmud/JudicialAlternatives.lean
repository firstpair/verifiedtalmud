import VerifiedTalmud.Catalog

namespace Talmud.JudicialAlternatives
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 4:1:2.
MODELING: Model only the two positive directions in the closing judicial guidance. The identities behind the individual proof texts are unspecified. -/

def guidance (clear : Prop) (investigate : Prop) (equity : Prop) := (clear → investigate) ∧ (¬clear → equity)

theorem minimumResponse (clear : Prop) (investigate : Prop) (equity : Prop) : guidance clear investigate equity → investigate ∨ equity := by
  unfold guidance at *
  grind

theorem certaintyDiagnostic (clear : Prop) (investigate : Prop) (equity : Prop) : guidance clear investigate equity → ¬(investigate ∧ equity) → (clear ↔ investigate) := by
  unfold guidance at *
  grind

end Talmud.JudicialAlternatives
