import VerifiedTalmud.Catalog
/-! 4a:17. The speech formula on 4a continues on 4b:1 with the outside clay mark. The model requires an outside mark whose removal is detectable. For exterior clay the defense against removal depends on peeling leaving a recognizable trace, as explained on 4b:1. -/
namespace Talmud.YohananExteriorClayMark
open Catalog

def words : List String := ["רבי", "יוחנן", "אמר"]

def context4bp1 : List String := ["נשעייה", "באמתא", "מלבר", "וניעבד", "מלגיו", "עביד", "חבריה", "מלבר", "ואמר", "דידי", "ודידיה", "הוא", "אי", "הכי", "השתא", "נמי", "דקפיל", "ליה", "חבריה", "ואמר", "דידי", "ודידיה", "הוא", "קילופא", "מידע", "ידיע"]
def markRecognizable (exterior obviousPeeling : Bool) := exterior && obviousPeeling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["רבי", "יוחנן", "אמר"]) ∧
    ((context4bp1.drop 0).take 3 = ["נשעייה", "באמתא", "מלבר"] ∧ (markRecognizable true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (visible : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["רבי", "יוחנן", "אמר"]) ∧
    ((context4bp1.drop 0).take 3 = ["נשעייה", "באמתא", "מלבר"] ∧ (markRecognizable true visible = visible)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases visible <;> decide

end Talmud.YohananExteriorClayMark
