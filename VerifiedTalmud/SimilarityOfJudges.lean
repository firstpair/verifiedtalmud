import VerifiedTalmud.Catalog

namespace Talmud.SimilarityOfJudges
open Catalog

/- SOURCE: Kiddushin 76b:7.
MODELING: Compare the objection restricting resemblance to Divine Presence cases with Nahman's ordinary appointment argument. -/

def special (presence : Prop) (resembles : Prop) (appointed : Prop) := appointed ∧ presence → resembles

def general (p : Person) (resembles : Prop) (appointed : Prop) := p=«rav-nachman-b-yaakov» ∧ (appointed → resembles)

theorem testingTheBroaderStandard (presence : Prop) (resembles : Prop) (appointed : Prop) : special presence resembles appointed ∧ ¬general «rav-nachman-b-yaakov» resembles appointed ↔ appointed ∧ ¬presence ∧ ¬resembles := by
  unfold special general at *
  grind

theorem whyAnotherVerseMatters (presence : Prop) (resembles : Prop) (appointed : Prop) : (appointed → presence) → (special presence resembles appointed ↔ general «rav-nachman-b-yaakov» resembles appointed) := by
  unfold special general at *
  grind

end Talmud.SimilarityOfJudges
