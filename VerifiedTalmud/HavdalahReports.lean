import VerifiedTalmud.Catalog

namespace Talmud.HavdalahReports
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 5:2:10.
MODELING: Compare Isaac Rabbah’s explicit festival scope with an always rule on occasions requiring separation. Silence outside the special case is not a negative ruling. -/

def special (p : Person) (afterSabbath : Prop) (festival : Prop) := p=«isaac-rabba» ∧ afterSabbath ∧ festival

def occasion (afterSabbath : Prop) (festival : Prop) := afterSabbath ∨ festival

theorem scopeDifference (afterSabbath : Prop) (festival : Prop) : occasion afterSabbath festival ∧ ¬special «isaac-rabba» afterSabbath festival ↔ (afterSabbath ↔ ¬festival) := by
  unfold special occasion at *
  grind

theorem sabbathRestriction (afterSabbath : Prop) (festival : Prop) : afterSabbath → (special «isaac-rabba» afterSabbath festival ↔ festival) := by
  unfold special at *
  grind

end Talmud.HavdalahReports
