import VerifiedTalmud.Catalog
/-! 57a:9. For the small disparities discussed, compare Rav Hisda’s stricter interpretation continued on 57b with one denying a remedy. Positive means an actual shortfall. Keep the transaction fixed and vary only whether the price differs. -/
namespace Talmud.ConsecratedPropertyOutsideTheOrdinaryThreshold
open Catalog

def words : List String := ["איבעית", "אימא", "לעולם", "בכדי", "אונאה", "ולא", "תיפוך", "ובדרב", "חסדא", "קמיפלגי", "דאמר", "מאי", "אין", "להם", "אונאה", "אינן", "בתורת", "אונאה"]

abbrev canRescind (strict positive : Bool) := strict && positive

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 7).take 2 = ["ובדרב", "חסדא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 2).take 5 = ["לעולם", "בכדי", "אונאה", "ולא", "תיפוך"] ∧
     (words.drop 11).take 7 = ["מאי", "אין", "להם", "אונאה", "אינן", "בתורת", "אונאה"]) ∧
    (canRescind true d = d ∧ canRescind false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 7).take 3 = ["ובדרב", "חסדא", "קמיפלגי"] ∧
     (words.drop 15).take 3 = ["אינן", "בתורת", "אונאה"]) ∧
    (canRescind true d ≠ canRescind false d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ConsecratedPropertyOutsideTheOrdinaryThreshold
