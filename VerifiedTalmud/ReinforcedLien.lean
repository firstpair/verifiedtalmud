import VerifiedTalmud.Catalog

namespace Talmud.ReinforcedLien
open Catalog

/- SOURCE: Ketubot 59b:4–5.
MODELING: Isolate Ashi’s analogy and the anonymous reinforcement answer for immediate effect on the husband’s lien. Treat reinforcement as the sole blocker within the model. -/

def base (p : Person) (inherent : Prop) (immediate : Prop) := p=«rav-ashi» ∧ (inherent → immediate)

def adjusted (inherent : Prop) (reinforced : Prop) (immediate : Prop) := immediate ↔ inherent ∧ ¬reinforced

theorem missingPremise (inherent : Prop) (reinforced : Prop) (immediate : Prop) : adjusted inherent reinforced immediate → inherent → (reinforced ↔ ¬immediate) := by
  unfold adjusted at *
  grind

theorem scopeOfCorrection (inherent : Prop) (reinforced : Prop) (immediate : Prop) : adjusted inherent reinforced immediate → (¬base «rav-ashi» inherent immediate ↔ inherent ∧ reinforced) := by
  unfold base adjusted at *
  grind

end Talmud.ReinforcedLien
