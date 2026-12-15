import VerifiedTalmud.Catalog
/-! 34a:12–14. Record the two grounds offered for restricting the sounding to daytime in their order of discussion. Separate the grounds for daytime and for straight blasts. The reply accepts the former while requiring another source for the latter. -/
namespace Talmud.TwoDaytimeDerivationsForShofar
open Catalog

def paragraph12 : List String := ["מאי", "לתלמודו", "הוא", "בא", "מיבעי", "ביום", "ולא", "בלילה"]
def paragraph13 : List String := ["ואידך", "ביום", "ולא", "בלילה", "מנא", "ליה", "נפקא", "ליה", "מביום", "הכפורים"]
def paragraph14 : List String := ["אי", "(ביום)", "הכפורים", "יליף", "נגמור", "נמי", "מיניה", "לפשוטה", "לפניה", "ופשוטה", "לאחריה", "והעברת", "תעבירו", "לא", "משמע", "להו"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev daySources := ["day of sounding", "Day of Atonement"]
abbrev jubileeSupport (dayWord straightReading : Bool) := (dayWord, straightReading)

theorem textualCase  :
    ((words.drop 4).take 4 = ["מיבעי", "ביום", "ולא", "בלילה"] ∧
     (words.drop 14).take 4 = ["נפקא", "ליה", "מביום", "הכפורים"]) ∧
    (daySources.length = 2 ∧ daySources.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 7 = ["נגמור", "נמי", "מיניה", "לפשוטה", "לפניה", "ופשוטה", "לאחריה"] ∧
     (words.drop 29).take 5 = ["והעברת", "תעבירו", "לא", "משמע", "להו"]) ∧
    ((jubileeSupport true false).1 = true ∧ (jubileeSupport true false).2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoDaytimeDerivationsForShofar
