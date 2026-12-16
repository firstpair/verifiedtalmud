import VerifiedTalmud.Catalog
/-! 63a:8–12. The wife authorized receipt while the agent reported delivery. Following the report defers effectiveness until delivery, unlike following the wife’s authorization. The earlier husband expressly referred to his wife’s words. The model compares the two possible controlling instructions to show why this detail matters when they conflict. -/
namespace Talmud.TheAgentsReportAndTheHusbandsWords
open Catalog

def paragraph8 : List String := ["ת\"ש", "הבא", "לי", "גיטי", "ואשתך", "אמרה", "התקבל", "לי", "גיטי", "התקבל", "לי", "גיטי", "ואשתך", "אמרה", "הבא", "לי", "גיטי", "והוא", "אמר", "הולך", "ותן", "לה", "זכי", "לה", "והתקבל", "לה", "רצה", "לחזור", "יחזור", "משהגיע", "גט", "לידה", "מגורשת"]
def paragraph9 : List String := ["מאי", "לאו", "קבלה", "אקבלה", "והולכה", "אהולכה"]
def paragraph10 : List String := ["לא", "קבלה", "אהולכה", "והולכה", "אקבלה"]
def paragraph11 : List String := ["אי", "קבלה", "אהולכה", "מכי", "מטי", "גיטא", "לידיה", "לאלתר", "ליהוי", "גיטא", "שמעת", "מינה", "דאדיבורא", "דידיה", "קא", "סמיך"]
def paragraph12 : List String := ["הכי", "השתא", "התם", "קאמר", "ליה", "הילך", "כמה", "שאמרה", "הכא", "מי", "קאמר", "ליה", "הילך", "כמה", "שאמרה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev immediate238 (wife agent explicitReference : Bool) := if explicitReference then wife else agent

theorem textualCase  :
    ((words.drop 9).take 8 = ["התקבל", "לי", "גיטי", "ואשתך", "אמרה", "הבא", "לי", "גיטי"] ∧
     (words.drop 29).take 4 = ["משהגיע", "גט", "לידה", "מגורשת"] ∧
     (words.drop 47).take 7 = ["מכי", "מטי", "גיטא", "לידיה", "לאלתר", "ליהוי", "גיטא"]) ∧
    (immediate238 true false false = false ∧ immediate238 true false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w a : Bool) :
    ((words.drop 62).take 13 = ["התם", "קאמר", "ליה", "הילך", "כמה", "שאמרה", "הכא", "מי", "קאמר", "ליה", "הילך", "כמה", "שאמרה"]) ∧
    (immediate238 w a true ≠ immediate238 w a false ↔ w ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

end Talmud.TheAgentsReportAndTheHusbandsWords
