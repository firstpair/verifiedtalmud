import VerifiedTalmud.Catalog

namespace Talmud.StovePositions
open Catalog

/- SOURCE: Shabbat 37a:10.
MODELING: Compare leaning beside the stove and leaving inside it. Include the two deemed ash equivalents as alternatives. Other restrictions are held fixed. -/

def allowed (leaning : Prop) (swept : Prop) (ash : Prop) (dim : Prop) (flax : Prop) := leaning ∨ swept ∨ ash ∨ dim ∨ flax

theorem placementMatters (swept : Prop) (ash : Prop) (dim : Prop) (flax : Prop) : ¬(allowed True swept ash dim flax ↔ allowed False swept ash dim flax) ↔ ¬swept ∧ ¬ash ∧ ¬dim ∧ ¬flax := by
  unfold allowed at *
  grind

theorem roleOfEquivalents (leaning : Prop) (swept : Prop) (ash : Prop) (dim : Prop) (flax : Prop) : ¬leaning → ¬swept → ¬ash → (allowed leaning swept ash dim flax ↔ dim ∨ flax) := by
  unfold allowed at *
  grind

end Talmud.StovePositions
