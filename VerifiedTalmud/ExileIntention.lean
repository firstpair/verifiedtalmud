import VerifiedTalmud.Catalog

namespace Talmud.ExileIntention
open Catalog

/- SOURCE: Jerusalem Talmud Makkot 2:5:1.
MODELING: Compare only the enemy exception to exile with Shimon's distinction. Intent means that intentionality is plausibly attributable in the wording of the Mishnah. -/

def blanket (enemy : Prop) := enemy

def limited (p : Person) (enemy : Prop) (intent : Prop) := p=«shimon-bar-yochai» ∧ enemy ∧ intent

theorem differenceOfExclusions (enemy : Prop) (intent : Prop) : ¬(blanket enemy ↔ limited «shimon-bar-yochai» enemy intent) ↔ enemy ∧ ¬intent := by
  unfold blanket limited at *
  grind

theorem relevanceTest (enemy : Prop) : ¬(limited «shimon-bar-yochai» enemy True ↔ limited «shimon-bar-yochai» enemy False) ↔ blanket enemy := by
  unfold blanket limited at *
  grind

end Talmud.ExileIntention
