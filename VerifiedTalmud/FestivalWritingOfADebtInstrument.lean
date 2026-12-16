import VerifiedTalmud.Catalog
/-! 18b:23. The lender trusts the borrower and the scribe has food. The mishna concerns the intermediate Festival days. Lack of trust suffices regardless of food, and lack of food suffices regardless of trust. -/
namespace Talmud.FestivalWritingOfADebtInstrument
open Catalog

def words : List String := ["מתני׳", "אין", "כותבין", "שטרי", "חוב", "במועד", "ואם", "אינו", "מאמינו", "או", "שאין", "לו", "מה", "יאכל", "הרי", "זה", "יכתוב"]

abbrev allowed441 (trust food : Bool) := !trust || !food

theorem textualCase (t f : Bool) :
    ((words.drop 1).take 5 = ["אין", "כותבין", "שטרי", "חוב", "במועד"] ∧
     (words.drop 6).take 11 = ["ואם", "אינו", "מאמינו", "או", "שאין", "לו", "מה", "יאכל", "הרי", "זה", "יכתוב"]) ∧
    (allowed441 t f = false ↔ t = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

theorem consequence (t f : Bool) :
    ((words.drop 6).take 11 = ["ואם", "אינו", "מאמינו", "או", "שאין", "לו", "מה", "יאכל", "הרי", "זה", "יכתוב"]) ∧
    (allowed441 false f = true ∧ allowed441 t false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

end Talmud.FestivalWritingOfADebtInstrument
