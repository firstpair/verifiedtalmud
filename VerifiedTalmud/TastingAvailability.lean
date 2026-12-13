import VerifiedTalmud.Catalog

namespace Talmud.TastingAvailability
open Catalog

/- SOURCE: Chullin 111b:8–11.
MODELING: Compare Abaye's absorption criterion with Rava's feasibility of tasting after Pappa's objection. Availability means a test can be made and does not guarantee a favorable result. -/

def origin (p : Person) (permittedOrigin : Prop) := p=abaye ∧ permittedOrigin

def feasible (p : Person) (personalTest : Prop) (cook : Prop) := p=rava ∧ (personalTest ∨ cook)

theorem pappaException (permittedOrigin : Prop) (personalTest : Prop) (cook : Prop) : ¬personalTest → (feasible rava personalTest cook ∧ ¬origin abaye permittedOrigin ↔ cook ∧ ¬permittedOrigin) := by
  unfold origin feasible at *
  grind

theorem differentInquiry (permittedOrigin : Prop) (personalTest : Prop) (cook : Prop) : origin abaye permittedOrigin → (¬feasible rava personalTest cook ↔ ¬personalTest ∧ ¬cook) := by
  unfold origin feasible at *
  grind

end Talmud.TastingAvailability
