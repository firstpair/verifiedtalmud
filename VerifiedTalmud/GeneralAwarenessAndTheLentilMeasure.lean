import VerifiedTalmud.Catalog
/-! 14b:14–15. Distinguish general knowledge of impurity from knowledge of the lentil-sized threshold. Preserve the unresolved result. Identify the place named after the concealment formula. Keep this inquiry separate from the preceding unresolved question. -/
namespace Talmud.GeneralAwarenessAndTheLentilMeasure
open Catalog

def paragraph14 : List String := ["לעולם", "דידע", "בטומאת", "שרץ", "וכגון", "דנגע", "בכעדשה", "ולא", "ידע", "כעדשה", "אי", "מטמא", "אי", "לא", "מטמא", "מאי", "כיון", "דידע", "דמטמא", "שרץ", "בעולם", "ידיעה", "היא", "או", "דלמא", "כיון", "דכעדשה", "לא", "ידע", "אי", "מטמא", "אי", "לא", "מטמא", "העלמה", "היא", "תיקו"]
def paragraph15 : List String := ["בעי", "רבי", "ירמיה", "בן", "בבל", "שעלה", "לארץ", "ישראל", "ונעלם", "ממנו", "מקום", "מקדש", "מהו"]

def words : List String := paragraph14 ++ paragraph15
abbrev broad (general : Bool) := general
abbrev specific (general detail : Bool) := general && detail

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 38).take 2 = ["רבי", "ירמיה"]) else
  false

theorem textualCase (g d : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 16).take 7 = ["כיון", "דידע", "דמטמא", "שרץ", "בעולם", "ידיעה", "היא"] ∧
     (words.drop 23).take 6 = ["או", "דלמא", "כיון", "דכעדשה", "לא", "ידע"] ∧
     (words.drop 36).take 1 = ["תיקו"]) ∧
    (broad g ≠ specific g d ↔ g = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 37).take 13 = ["בעי", "רבי", "ירמיה", "בן", "בבל", "שעלה", "לארץ", "ישראל", "ונעלם", "ממנו", "מקום", "מקדש", "מהו"]) ∧
    (paragraph15.drop 10 = ["מקום","מקדש","מהו"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GeneralAwarenessAndTheLentilMeasure
