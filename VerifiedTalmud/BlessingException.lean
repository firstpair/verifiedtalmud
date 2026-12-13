import VerifiedTalmud.Catalog

namespace Talmud.BlessingException
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 5:5:8.
MODELING: Huna bar Aha’s report singles out the blessing as an exception to the negative reading of looking down. Apply the polarity test only to the cited class. -/

def reading (p : Person) (looking : Prop) (exceptional : Prop) (curse : Prop) := p=«rebbi-huna-b-aha» ∧ (looking ∧ ¬exceptional → curse) ∧ (looking ∧ exceptional → ¬curse)

theorem identifyingException (looking : Prop) (exceptional : Prop) (curse : Prop) : reading «rebbi-huna-b-aha» looking exceptional curse → looking → (exceptional ↔ ¬curse) := by
  unfold reading at *
  grind

theorem universalCorrection  : reading «rebbi-huna-b-aha» True True False ∧ ¬(True → False) := by
  unfold reading at *
  grind

end Talmud.BlessingException
