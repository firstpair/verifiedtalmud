import VerifiedTalmud.Catalog

namespace Talmud.ElephantFeed
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 18:1:8.
MODELING: Nathan’s challenge uses elephant food to test an unrestricted inference. Compare a hypothetical availability condition, not a ruling supplied in this paragraph. -/

def broad (p : Person) (feed : Prop) (movable : Prop) := p=«rabbi-natan-habavli» ∧ (feed → movable)

def limited (feed : Prop) (movable : Prop) (available : Prop) := feed ∧ available → movable

theorem pressureCase (feed : Prop) (movable : Prop) (available : Prop) : feed → ¬movable → (limited feed movable available ↔ ¬available) := by
  unfold limited at *
  grind

theorem noExceptionBySpecies (feed : Prop) (movable : Prop) (available : Prop) : feed → ¬movable → ¬available → ¬broad «rabbi-natan-habavli» feed movable ∧ limited feed movable available := by
  unfold broad limited at *
  grind

end Talmud.ElephantFeed
