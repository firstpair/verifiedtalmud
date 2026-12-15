import VerifiedTalmud.Catalog
/-! 35b:4–5. The list holds the four details of the verse: cattle, sheep, wine and strong drink. The flags mark that the item is produce of produce and that it grows from the ground. Like the details, it must be both. The English names Rav Yehuda of Diskarta and Rava in the preceding paragraph; these paragraphs name no one. -/
namespace Talmud.MoneyForAllThatYourHeartDesires
open Catalog

def paragraph4 : List String := ["(דברים", "יד,", "כו)", "ונתת", "הכסף", "בכל", "אשר", "תאוה", "נפשך", "כלל", "בבקר", "ובצאן", "וביין", "ובשכר", "פרט", "ובכל", "אשר", "תשאלך", "נפשך", "חזר", "וכלל"]
def paragraph5 : List String := ["כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "פרי", "מפרי", "וגידולי", "קרקע", "אף", "כל", "פרי", "מפרי", "וגידולי", "קרקע"]

def words : List String := paragraph4 ++ paragraph5
abbrev details : List String := ["cattle", "sheep", "wine", "strong drink"]
abbrev buyable (fruitOfFruit growsFromGround : Bool) : Bool := fruitOfFruit && growsFromGround

theorem textualCase (n : Nat) :
    ((words.drop 10).take 5 = ["בבקר", "ובצאן", "וביין", "ובשכר", "פרט"]) ∧
    (n + details.length = n + 4) := by
  refine ⟨by decide, ?_⟩
  simp [details]

theorem consequence (f g : Bool) :
    ((words.drop 30).take 7 = ["מה", "הפרט", "מפורש", "פרי", "מפרי", "וגידולי", "קרקע"]) ∧
    (buyable f g = true ↔ f = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases g <;> decide

end Talmud.MoneyForAllThatYourHeartDesires
