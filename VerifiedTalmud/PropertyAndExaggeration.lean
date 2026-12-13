import VerifiedTalmud.Catalog

namespace Talmud.PropertyAndExaggeration
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 3:8:8.
MODELING: Use the alternative resolution distinguishing a restriction on property from a personal penalty. Restrict the contrast to the explicit property formula. -/

def rule (binding : Prop) (property : Prop) (prohibited : Prop) (sanction : Prop) := binding ∧ property → prohibited ∧ ¬sanction

def shortcut (prohibited : Prop) (sanction : Prop) := prohibited → sanction

theorem twoDifferentEffects (binding : Prop) (property : Prop) (prohibited : Prop) (sanction : Prop) : rule binding property prohibited sanction → binding → property → ¬shortcut prohibited sanction := by
  unfold rule shortcut at *
  grind

theorem missingPremiseReconstruction (binding : Prop) (property : Prop) (prohibited : Prop) (sanction : Prop) : rule binding property prohibited sanction → shortcut prohibited sanction → binding → ¬property := by
  unfold rule shortcut at *
  grind

end Talmud.PropertyAndExaggeration
