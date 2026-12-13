import VerifiedTalmud.Catalog

namespace Talmud.WitnessAppeals
open Catalog

/- SOURCE: Sanhedrin 29a:19–23.
MODELING: Model the two proverbs as blocking respectively the economic warning and the mortality warning. Test whether the separate appeal Rav Ashi reports concerning contempt by hirers still stands. No psychology of actual witnesses is implied. -/

def firstSurvives (p : Person) (livelihood : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ¬livelihood

def nextSurvives (p : Person) (fate : Prop) := p=rava ∧ ¬fate

def lastSurvives (p : Person) (disdain : Prop) := p=«rav-ashi» ∧ disdain

theorem residualAppeal (livelihood : Prop) (fate : Prop) (disdain : Prop) : livelihood → fate → (firstSurvives «rav-yehudah-b-yechezkel» livelihood ∨ nextSurvives rava fate ∨ lastSurvives «rav-ashi» disdain ↔ disdain) := by
  unfold firstSurvives nextSurvives lastSurvives at *
  grind

theorem failureOfAllThree (livelihood : Prop) (fate : Prop) (disdain : Prop) : ¬(firstSurvives «rav-yehudah-b-yechezkel» livelihood ∨ nextSurvives rava fate ∨ lastSurvives «rav-ashi» disdain) ↔ livelihood ∧ fate ∧ ¬disdain := by
  unfold firstSurvives nextSurvives lastSurvives at *
  grind

end Talmud.WitnessAppeals
