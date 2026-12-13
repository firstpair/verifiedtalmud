import VerifiedTalmud.Catalog

namespace Talmud.PriestReports
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 3:7:4.
MODELING: Compare the scope of the priest requirement in the two reports of Shimon bar Yohai. The first mentions only the bull, which does not assert an exemption for the goat. -/

def firstReport (p : Person) (bull : Prop) := p=«shimon-bar-yochai» ∧ bull

def secondReport (p : Person) (bull : Prop) (goat : Prop) := p=«shimon-bar-yochai» ∧ bull ∧ goat

theorem contentInclusion (bull : Prop) (goat : Prop) : secondReport «shimon-bar-yochai» bull goat → firstReport «shimon-bar-yochai» bull := by
  unfold firstReport secondReport at *
  grind

theorem openQuestion  : firstReport «shimon-bar-yochai» True ∧ secondReport «shimon-bar-yochai» True True ∧ ¬secondReport «shimon-bar-yochai» True False := by
  unfold firstReport secondReport at *
  grind

end Talmud.PriestReports
