import VerifiedTalmud.Catalog

namespace Talmud.DecreeOrScripture
open Catalog

/- SOURCE: Temurah 11b:17–18.
MODELING: Abaye proposes a rabbinic restriction keyed to weakening. Suppose these two possible sources of prohibition exhaust the inquiry. -/

def decree (p : Person) (weakens : Prop) (rabbinic : Prop) := p=abaye ∧ (rabbinic ↔ weakens)

def sources (rabbinic : Prop) (torah : Prop) (forbidden : Prop) := forbidden ↔ rabbinic ∨ torah

theorem failureToDistinguishSources (weakens : Prop) (rabbinic : Prop) : decree abaye weakens rabbinic → weakens → sources rabbinic True True ∧ sources rabbinic False True := by
  unfold decree sources at *
  grind

theorem whatWouldDistinguish (weakens : Prop) (rabbinic : Prop) (torah : Prop) (forbidden : Prop) : decree abaye weakens rabbinic → ¬weakens → sources rabbinic torah forbidden → (torah ↔ forbidden) := by
  unfold decree sources at *
  grind

end Talmud.DecreeOrScripture
