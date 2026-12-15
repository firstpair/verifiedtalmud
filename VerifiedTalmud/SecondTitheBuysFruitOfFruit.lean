import VerifiedTalmud.Catalog
/-! 54b:20–21. “For anything your soul desires” is a generalization, cattle, sheep, wine and strong drink a detail, and a generalization again. Only what resembles the detail: fruit born of fruit and growing from the ground; flags: born of fruit, grows from the ground. -/
namespace Talmud.SecondTitheBuysFruitOfFruit
open Catalog

def paragraph20 : List String := ["דתניא", "(דברים", "יד,", "כו)", "ונתת", "הכסף", "בכל", "אשר", "תאוה", "נפשך", "כלל", "בבקר", "ובצאן", "וביין", "ובשכר", "פרט", "ובכל", "אשר", "תשאלך", "נפשך", "חזר", "וכלל"]
def paragraph21 : List String := ["כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "פרי", "מפרי", "וגידולי", "קרקע", "אף", "כל", "פרי", "מפרי", "וגידולי", "קרקע"]

def words : List String := paragraph20 ++ paragraph21
abbrev purchasable (fromFruit fromGround : Bool) : Bool := fromFruit && fromGround

theorem textualCase  :
    ((words.drop 4).take 7 = ["ונתת", "הכסף", "בכל", "אשר", "תאוה", "נפשך", "כלל"]) ∧
    (purchasable true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 31).take 7 = ["מה", "הפרט", "מפורש", "פרי", "מפרי", "וגידולי", "קרקע"]) ∧
    (purchasable a b = (a && b) ∧ purchasable true false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SecondTitheBuysFruitOfFruit
