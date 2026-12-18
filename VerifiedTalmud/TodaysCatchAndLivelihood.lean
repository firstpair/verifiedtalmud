import VerifiedTalmud.Catalog
/-! 16b:1. Rabbi Yohanan distinguishes two exceptional sales at 16a:20. Track availability of the stated justifications. Honor alone does not explain the catch. Compare the two sales separately, allowing the rationale of parental honor only for the expected inheritance. -/
namespace Talmud.TodaysCatchAndLivelihood
open Catalog

def words : List String := ["משום", "כדי", "חייו"]

def context16ap20 : List String := ["ומאי", "שנא", "רישא", "ומאי", "שנא", "סיפא", "אמר", "רבי", "יוחנן", "סיפא", "מה", "שאירש", "מאבא", "היום", "משום", "כבוד", "אביו", "מה", "שתעלה", "מצודתי", "היום"]
abbrev exception2124 (catchToday inheritanceToday livelihood honor : Bool) := (catchToday && livelihood) || (inheritanceToday && honor)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context16ap20.drop 7).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (l h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["משום", "כדי", "חייו"]) ∧
    (exception2124 true false l h = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases h <;> decide

theorem consequence (l h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["משום", "כדי", "חייו"]) ∧
    ((exception2124 true false l h = true ∧ exception2124 false true l h = false) ↔ l = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases h <;> decide

end Talmud.TodaysCatchAndLivelihood
