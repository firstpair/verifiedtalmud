import VerifiedTalmud.Catalog

namespace Talmud.MorningSealCorrection
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 2:3:2.
MODELING: Analyze the proposed understanding of following the seal in the morning prayer example, before Aha's qualification. Compare with a stricter demand that both the earlier mention and the conclusion match. -/

def correctable (morningEnd : Prop) := morningEnd

def uniform (eveningMention : Prop) (morningEnd : Prop) := ¬eveningMention ∧ morningEnd

theorem distinguishingCorrection (eveningMention : Prop) (morningEnd : Prop) : correctable morningEnd ∧ ¬uniform eveningMention morningEnd ↔ eveningMention ∧ morningEnd := by
  unfold correctable uniform at *
  grind

theorem identifyingTheSourceOfError (eveningMention : Prop) (morningEnd : Prop) : ¬uniform eveningMention morningEnd → ¬eveningMention → ¬correctable morningEnd := by
  unfold correctable uniform at *
  grind

end Talmud.MorningSealCorrection
