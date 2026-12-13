import VerifiedTalmud.Catalog

namespace Talmud.RoyalPresence
open Catalog

/- SOURCE: Sanhedrin 96b:1.
MODELING: Hisda and Isaac bar Avudimi are reported without a mapping to the two explanations. Model each possible assignment of portrait or fear. The king meant is Nebuchadnezzar. Neither explanation requires bodily presence. -/

def portrait (firstPortrait : Prop) (p : Person) :=
  (p=«rav-chisda» ∧ firstPortrait) ∨ (p=«rav-yitzhak-b-avudimi» ∧ ¬firstPortrait)

theorem opposite (a : Prop) : portrait a «rav-chisda» ↔ ¬portrait a «rav-yitzhak-b-avudimi» := by
  have h : «rav-chisda» ≠ «rav-yitzhak-b-avudimi» := by decide
  unfold portrait; grind

theorem openReading (p : Person) (h : p=«rav-chisda» ∨ p=«rav-yitzhak-b-avudimi») : ¬(∀ a : Prop, portrait a p) ∧ ¬(∀ a : Prop, ¬portrait a p) := by
  have x : «rav-chisda» ≠ «rav-yitzhak-b-avudimi» := by decide
  unfold portrait
  constructor <;> intro f <;> have i := f True <;> have j := f False <;> grind

end Talmud.RoyalPresence
