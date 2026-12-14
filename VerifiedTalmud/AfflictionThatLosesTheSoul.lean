import VerifiedTalmud.Catalog
/-! 74b:9–10. The first flag says the deprivation can cost a life, the second that the subject is forbidden relations. The affliction meant is one whose absence brings loss of the soul, namely eating and drinking. The Gemara rules out forbidden relations; the affliction is one that involves loss of the soul and is not about relations. -/
namespace Talmud.AfflictionThatLosesTheSoul
open Catalog

def paragraph9 : List String := ["ואם", "נפשך", "לומר", "הרי", "הוא", "אומר", "(ויקרא", "כג,", "ל)", "והאבדתי", "את", "הנפש", "ההיא", "ענוי", "שהוא", "אבידת", "הנפש", "ואיזה", "זה", "זה", "אכילה", "ושתיה"]
def paragraph10 : List String := ["מאי", "ואם", "נפשך", "לומר", "וכי", "תימא", "בעריות", "קא", "מישתעי", "קרא", "הרי", "הוא", "אומר", "והאבדתי", "הנפש", "ענוי", "שיש", "בו", "אבידת", "נפש", "ואי", "זה", "זה", "זה", "אכילה", "ושתיה"]

def words : List String := paragraph9 ++ paragraph10
abbrev isAffliction (lossOfSoul forbiddenRelations : Bool) : Bool := lossOfSoul && !forbiddenRelations

theorem textualCase  :
    ((words.drop 13).take 4 = ["ענוי", "שהוא", "אבידת", "הנפש"]) ∧
    (isAffliction true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 26).take 6 = ["וכי", "תימא", "בעריות", "קא", "מישתעי", "קרא"]) ∧
    (isAffliction a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AfflictionThatLosesTheSoul
