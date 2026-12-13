import VerifiedTalmud.Catalog

namespace Talmud.RetainedHold
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 3:1:14.
MODELING: The qualification attributed to Yohanan ben Marius. Read it here as restricting the proposed permission. No identification with other sages named Yohanan. -/

def ordinary (coals : Prop) := coals

def qualified (coals : Prop) (held : Prop) := coals ∧ held

theorem releaseGap (coals : Prop) (held : Prop) : ordinary coals ∧ ¬qualified coals held ↔ coals ∧ ¬held := by
  unfold ordinary qualified at *
  grind

theorem independentConditions (coals : Prop) (held : Prop) : ¬qualified False held ∧ (qualified coals True ↔ ordinary coals) := by
  unfold ordinary qualified at *
  grind

end Talmud.RetainedHold
