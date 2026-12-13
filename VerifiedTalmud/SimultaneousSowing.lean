import VerifiedTalmud.Catalog

namespace Talmud.SimultaneousSowing
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 3:4:13.
MODELING: Treat Rabbi Josiah's combination of three kinds in one hand movement as a necessary condition only. -/

def required (wheat : Prop) (barley : Prop) (grape : Prop) (sameHand : Prop) (liable : Prop) := liable → wheat ∧ barley ∧ grape ∧ sameHand

theorem missingKind (wheat : Prop) (barley : Prop) (grape : Prop) (sameHand : Prop) (liable : Prop) : required wheat barley grape sameHand liable → wheat → barley → sameHand → ¬grape → ¬liable := by
  unfold required at *
  grind

theorem separateOccasions (wheat : Prop) (barley : Prop) (grape : Prop) (sameHand : Prop) (liable : Prop) : required wheat barley grape sameHand liable → wheat → barley → grape → ¬sameHand → ¬liable ∧ required True True True True False := by
  unfold required at *
  grind

end Talmud.SimultaneousSowing
