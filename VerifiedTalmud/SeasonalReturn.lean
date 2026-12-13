import VerifiedTalmud.Catalog

namespace Talmud.SeasonalReturn
open Catalog

/- SOURCE: Shabbat 45b:2.
MODELING: Use the two explicit near-town and seasonal patterns, with true indicating entry during that season. Compare a summer-only absence test to Rabbi’s year-round absence. -/

def seasonal (summer : Prop) := ¬summer

def fullYear (p : Person) (summer : Prop) (rains : Prop) := p=rabi ∧ ¬summer ∧ ¬rains

theorem changedCategory (summer : Prop) (rains : Prop) : seasonal summer ∧ ¬fullYear rabi summer rains ↔ ¬summer ∧ rains := by
  unfold seasonal fullYear at *
  grind

theorem rainSensitivity (summer : Prop) : fullYear rabi summer False ∧ ¬fullYear rabi summer True ↔ ¬summer := by
  unfold fullYear at *
  grind

end Talmud.SeasonalReturn
