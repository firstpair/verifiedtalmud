import VerifiedTalmud.Catalog
/-! 18a:15. Separate the initial question from the following two-word appeal to the end of the mishna. Yosei’s statement about what the priest holds begins on 18b. Preserve the attribution at the boundary. -/
namespace Talmud.TheObjectionIntroducingYoseisLaterClause
open Catalog

def words : List String := ["ומי", "מצית", "אמרת", "הכי", "והתני", "סיפא", "שהיה", "רבי", "יוסי", "אומר"]

abbrev teacher := «rabbi-yose-b-chalafta»
abbrev objection := words.take 4
abbrev citedVoice := words.drop 7

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 6 = ["ומי", "מצית", "אמרת", "הכי", "והתני", "סיפא"]) ∧
    (objection.length = 4 ∧ (words.drop 4).take 2 = ["והתני","סיפא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 4 = ["שהיה", "רבי", "יוסי", "אומר"]) ∧
    (teacher = «rabbi-yose-b-chalafta» ∧ citedVoice = ["רבי","יוסי","אומר"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheObjectionIntroducingYoseisLaterClause
