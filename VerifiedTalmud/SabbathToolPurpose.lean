import VerifiedTalmud.Catalog

namespace Talmud.SabbathToolPurpose
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 17:2:4.
MODELING: The original begins with a need distinction translated at the end of the preceding English unit. Consider both classes of designated implements and only the stated ground for moving them. -/

def rule (ordinary : Prop) (needed : Prop) (move : Prop) := move ↔ ordinary ∨ needed

def needOnly (needed : Prop) (move : Prop) := move ↔ needed

theorem differenceFromAGeneralNeedTest (ordinary : Prop) (needed : Prop) (move : Prop) : rule ordinary needed move → (¬needOnly needed move ↔ ordinary ∧ ¬needed) := by
  unfold rule needOnly at *
  grind

theorem whatRefusalMeans (ordinary : Prop) (needed : Prop) (move : Prop) : rule ordinary needed move → (¬move ↔ ¬ordinary ∧ ¬needed) ∧ (move → ¬ordinary → needed) := by
  unfold rule at *
  grind

end Talmud.SabbathToolPurpose
