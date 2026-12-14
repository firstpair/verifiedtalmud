import VerifiedTalmud.Catalog

namespace Talmud.LexicalSurplus
open Catalog

/- SOURCE: Makkot 23a:9.
MODELING: Isolate the textual reasoning in Hisda’s report of Yohanan. Ordinary means the basic reading remains required, alternative means another wording would express it, and second marks the extra reading. Assume deliberate wording. -/

def inference (a b : Person) (o w s : Prop) := a=«rav-chisda» ∧ b=«rabbi-yochanan-b-napacha» ∧ (o ∧ w → s)

theorem replyToRedundancy (ordinary : Prop) (alternative : Prop) (second : Prop) : inference «rav-chisda» «rabbi-yochanan-b-napacha» ordinary alternative second → ordinary → alternative → ordinary ∧ second := by
  unfold inference at *
  grind

theorem dependenceOnSubstitute  : inference «rav-chisda» «rabbi-yochanan-b-napacha» True False False ∧ inference «rav-chisda» «rabbi-yochanan-b-napacha» True False True ∧ ¬inference «rav-chisda» «rabbi-yochanan-b-napacha» True True False := by
  unfold inference at *
  grind

end Talmud.LexicalSurplus
