import VerifiedTalmud.Catalog
/-! 62b:1. Rabba bar Rav Hanan challenges Abaye from the sailor’s six months. Compare a sailor away now with and without a continuing vow, assuming an early return is possible. Abaye distinguishes the option available upon return. This is a model of availability without a numerical claim about distress. -/
namespace Talmud.BreadInTheBasketAndTheSailor
open Catalog

def words : List String := ["אכולהו", "והא", "ששה", "חדשים", "קאמר", "אינו", "דומה", "מי", "שיש", "לו", "פת", "בסלו", "למי", "שאין", "לו", "פת", "בסלו"]

abbrev barred1664 (vow away : Bool) := vow || away
abbrev availableOnReturn1664 (vow : Bool) := !vow
def inPassage (p : Person) : Bool := [«rabbah-b-rav-chanan»,«abaye»].contains p

theorem textualCase (a : Bool) :
    (inPassage «rabbah-b-rav-chanan» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 5 = ["אכולהו", "והא", "ששה", "חדשים", "קאמר"]) ∧
    (barred1664 true a = barred1664 false a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbah-b-rav-chanan» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 12 = ["אינו", "דומה", "מי", "שיש", "לו", "פת", "בסלו", "למי", "שאין", "לו", "פת", "בסלו"]) ∧
    (barred1664 true true = barred1664 false true ∧ availableOnReturn1664 true ≠ availableOnReturn1664 false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BreadInTheBasketAndTheSailor
