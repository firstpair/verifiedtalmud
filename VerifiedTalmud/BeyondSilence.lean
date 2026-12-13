import VerifiedTalmud.Catalog

namespace Talmud.BeyondSilence
open Catalog

/- SOURCE: Avodah Zarah 19b:9–10.
MODELING: Apply the continuation to Alexandri’s citation. Distinguish restraint alone from the additional duty to do good. -/

def first (p : Person) (guarded : Prop) := p=«rabbi-alexandri» ∧ guarded

def continuation (guarded : Prop) (good : Prop) (compliant : Prop) := compliant ↔ guarded ∧ good

theorem sleepObjection (guarded : Prop) (good : Prop) (compliant : Prop) : continuation guarded good compliant → first «rabbi-alexandri» guarded → (¬compliant ↔ ¬good) := by
  unfold first continuation at *
  grind

theorem positiveActionAlone (guarded : Prop) (good : Prop) (compliant : Prop) : continuation guarded good compliant → good → (compliant ↔ first «rabbi-alexandri» guarded) := by
  unfold first continuation at *
  grind

end Talmud.BeyondSilence
