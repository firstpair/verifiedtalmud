import VerifiedTalmud.Catalog
/-! 113b:17–18. Its designation passes the first test while its lack of fitness for sacrifice defeats the second. Track only the two textual filters in this exchange. Other conditions for liability are outside the comparison. -/
namespace Talmud.AnOfferingInNameAndFitnessForTheEntrance
open Catalog

def paragraph17 : List String := ["ורמינהי", "(ויקרא", "יז,", "ד)", "או", "קרבן", "שומע", "אני", "אפילו", "קדשי", "בדק", "הבית", "שנקראו", "קרבן", "שנאמר", "(במדבר", "לא,", "נ)", "ונקרב", "את", "קרבן", "ה'"]
def paragraph18 : List String := ["ת\"ל", "ואל", "פתח", "אהל", "מועד", "לא", "הביאו", "מי", "שראוי", "לבא", "באהל", "מועד", "יצאו", "קדשי", "בדק", "הבית", "שאינן", "ראוין"]

def words : List String := paragraph17 ++ paragraph18
abbrev included (calledOffering fit : Bool) := calledOffering && fit

theorem textualCase  :
    ((words.drop 8).take 6 = ["אפילו", "קדשי", "בדק", "הבית", "שנקראו", "קרבן"] ∧
     (words.drop 34).take 6 = ["יצאו", "קדשי", "בדק", "הבית", "שאינן", "ראוין"]) ∧
    (included true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n f : Bool) :
    ((words.drop 29).take 5 = ["מי", "שראוי", "לבא", "באהל", "מועד"]) ∧
    ((n ≠ included n f) ↔ n = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases f <;> decide

end Talmud.AnOfferingInNameAndFitnessForTheEntrance
