import VerifiedTalmud.Catalog

namespace Talmud.RainAndReturn
open Catalog

/- SOURCE: Taanit 8b:15.
MODELING: Treat Yohanan's homily as a two-step license to read the comparison of return with watercourses as a comparison with rain. Distinguish success of this proof from truth of its conclusion. -/

def homily (p : Person) (channelsRain : Prop) (comparison : Prop) (rainGreat : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (comparison ∧ channelsRain → rainGreat)

theorem necessityOfAMissingLink (channelsRain : Prop) (comparison : Prop) (rainGreat : Prop) : homily «rabbi-yochanan-b-napacha» channelsRain comparison rainGreat → comparison → ¬rainGreat → ¬channelsRain := by
  unfold homily at *
  grind

theorem exhaustionOfFailedCases (channelsRain : Prop) (comparison : Prop) (rainGreat : Prop) : ¬rainGreat → (homily «rabbi-yochanan-b-napacha» channelsRain comparison rainGreat ↔ ¬channelsRain ∨ ¬comparison) := by
  unfold homily at *
  grind

end Talmud.RainAndReturn
