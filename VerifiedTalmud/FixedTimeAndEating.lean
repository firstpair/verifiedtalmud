import VerifiedTalmud.Catalog

namespace Talmud.FixedTimeAndEating
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 7:4:3.
MODELING: Use Rabbi’s inclusion of the listed communal obligations and the ensuing distinction between permission to offer and permission to eat under impurity. Pesach marks the eating-centered exception. -/

def fixedRule (p : Person) (fixedTime : Prop) (offered : Prop) := p=rabi ∧ (fixedTime → offered)

def eating (pesach : Prop) (eaten : Prop) := eaten → pesach

theorem refutingUniformTransfer (fixedTime : Prop) (offered : Prop) (pesach : Prop) (eaten : Prop) : fixedRule rabi fixedTime offered → eating pesach eaten → fixedTime → ¬pesach → ¬(offered → eaten) := by
  unfold fixedRule eating at *
  grind

theorem identifyingTheException (fixedTime : Prop) (offered : Prop) (pesach : Prop) (eaten : Prop) : fixedRule rabi fixedTime offered → eating pesach eaten → fixedTime → (offered → eaten) → pesach ∧ eating pesach False := by
  unfold fixedRule eating at *
  grind

end Talmud.FixedTimeAndEating
