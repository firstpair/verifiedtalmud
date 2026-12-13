import VerifiedTalmud.Catalog

namespace Talmud.SabbathUseIntent
open Catalog

/- SOURCE: Shabbat 109b:4.
MODELING: Restrict to ordinary drinks and palm water in the stated comparison. Compare a class-only shortcut with a reading that also permits the latter when drunk for thirst. This is not medical advice. -/

def rule (ordinary : Prop) (exceptional : Prop) (thirst : Prop) (permitted : Prop) := permitted ↔ ordinary ∨ (exceptional ∧ thirst)

def shortcut (ordinary : Prop) (permitted : Prop) := permitted ↔ ordinary

theorem purposeMatters (ordinary : Prop) (exceptional : Prop) (thirst : Prop) (permitted : Prop) : rule ordinary exceptional thirst permitted → (¬shortcut ordinary permitted ↔ ¬ordinary ∧ exceptional ∧ thirst) := by
  unfold rule shortcut at *
  grind

theorem roleOfTheOrdinaryCategory (ordinary : Prop) (exceptional : Prop) (thirst : Prop) (permitted : Prop) : rule ordinary exceptional thirst permitted → ¬thirst → (permitted ↔ ordinary) ∧ (ordinary → rule ordinary exceptional True True) := by
  unfold rule at *
  grind

end Talmud.SabbathUseIntent
