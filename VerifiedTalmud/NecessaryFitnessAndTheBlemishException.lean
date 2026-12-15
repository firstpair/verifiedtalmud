import VerifiedTalmud.Catalog
/-! 102b:2–5. Encode only the necessary condition on receiving a share. A minor is fit to eat but receives no share. An impure priest can serve in the communal case without receiving a share. A blemished priest requires an explicit exception to the necessity of service fitness. -/
namespace Talmud.NecessaryFitnessAndTheBlemishException
open Catalog

def paragraph2 : List String := ["כל", "שאינו", "ראוי", "וכו':", "ולא", "והרי", "בעל", "מום", "דלא", "ראוי", "לעבודה", "וחולק", "ותו", "הא", "ראוי", "לעבודה", "חולק", "הרי", "טמא", "בקרבנות", "ציבור", "דראוי", "לעבודה", "ואינו", "חולק"]
def paragraph3 : List String := ["ראוי", "לאכיל'", "קאמר"]
def paragraph4 : List String := ["והרי", "קטן", "דראוי", "לאכילה", "ואינו", "חולק", "הא", "לא", "קתני"]
def paragraph5 : List String := ["השתא", "דאתית", "להכי", "לעולם", "כדקאמר", "מעיקרא", "אי", "משום", "טמא", "טמא", "לא", "קתני", "ואי", "משום", "בעל", "מום", "רחמנא", "רבייה:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev consistent (fit exceptionCase share : Bool) := !share || fit || exceptionCase

theorem textualCase  :
    ((words.drop 5).take 7 = ["והרי", "בעל", "מום", "דלא", "ראוי", "לעבודה", "וחולק"] ∧
     (words.drop 25).take 3 = ["ראוי", "לאכיל'", "קאמר"] ∧
     (words.drop 28).take 9 = ["והרי", "קטן", "דראוי", "לאכילה", "ואינו", "חולק", "הא", "לא", "קתני"]) ∧
    (consistent true false false = true ∧ consistent false false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    ((words.drop 43).take 6 = ["אי", "משום", "טמא", "טמא", "לא", "קתני"] ∧
     (words.drop 49).take 6 = ["ואי", "משום", "בעל", "מום", "רחמנא", "רבייה:"]) ∧
    ((consistent true false false = true ∧ consistent false e true = true) ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.NecessaryFitnessAndTheBlemishException
