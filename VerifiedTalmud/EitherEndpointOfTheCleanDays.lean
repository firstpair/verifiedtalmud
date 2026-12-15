import VerifiedTalmud.Catalog
/-! 69a:9–10. Assume clean results and no contrary evidence. Only the two endpoint routes to establishing the seven days are tested. Compare the combined test with the suggested rule requiring an initial examination. -/
namespace Talmud.EitherEndpointOfTheCleanDays
open Catalog

def paragraph9 : List String := ["ואשמועינן", "התם", "תחלתן", "אע\"פ", "שאין", "סופן", "והכא", "קמ\"ל", "סופן", "אע\"פ", "שאין", "תחלתן"]
def paragraph10 : List String := ["דמהו", "דתימא", "תחלתן", "אף", "על", "פי", "שאין", "סופן", "הוא", "דאמרינן", "דאוקמינהו", "אחזקייהו", "אבל", "סופן", "אע\"פ", "שאין", "תחלתן", "לא", "קמ\"ל"]

def words : List String := paragraph9 ++ paragraph10
abbrev enough (allowLast first last : Bool) := first || (allowLast && last)

theorem textualCase (f l : Bool) :
    ((words.drop 2).take 4 = ["תחלתן", "אע\"פ", "שאין", "סופן"] ∧
     (words.drop 8).take 4 = ["סופן", "אע\"פ", "שאין", "תחלתן"]) ∧
    (enough true f l = enough true l f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

theorem consequence (f l : Bool) :
    ((words.drop 22).take 9 = ["דאוקמינהו", "אחזקייהו", "אבל", "סופן", "אע\"פ", "שאין", "תחלתן", "לא", "קמ\"ל"]) ∧
    (enough true f l ≠ enough false f l ↔ f = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

end Talmud.EitherEndpointOfTheCleanDays
