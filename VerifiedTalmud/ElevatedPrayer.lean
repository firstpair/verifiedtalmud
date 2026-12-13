import VerifiedTalmud.Catalog

namespace Talmud.ElevatedPrayer
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:9:8.
MODELING: Compare Aha and Ada’s reports from Yohanan. Restrict to the bodily case where the continuation expressly allows waiting. -/

def place (p : Person) (elevated : Prop) := p=«rebbi-aha-b-rebbi-simeon» ∧ elevated

def body (p : Person) (urgent : Prop) (canWait : Prop) := p=«rebbi-ada-b-simeon» ∧ urgent ∧ ¬canWait

theorem placeAlone (elevated : Prop) (urgent : Prop) (canWait : Prop) : place «rebbi-aha-b-rebbi-simeon» elevated ∧ ¬body «rebbi-ada-b-simeon» urgent canWait ↔ elevated ∧ (¬urgent ∨ canWait) := by
  unfold place body at *
  grind

theorem remainingObstacle (elevated : Prop) (urgent : Prop) (canWait : Prop) : ¬elevated → (place «rebbi-aha-b-rebbi-simeon» elevated ∨ body «rebbi-ada-b-simeon» urgent canWait ↔ urgent ∧ ¬canWait) := by
  unfold place body at *
  grind

end Talmud.ElevatedPrayer
