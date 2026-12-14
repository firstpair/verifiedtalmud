import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 38a:4–5. The first flag is an interior; the second is contact with impurity. The first flag marks a vessel purified by immersion; the second an interior. -/
namespace Talmud.VesselWithoutInterior
open Catalog

def paragraph4 : List String := ["כלי", "חרס", "בתוכו", "תלה", "רחמנא", "אית", "ליה", "תוך", "איטמי", "ליה", "לית", "ליה", "תוך", "לא", "איטמי", "ליה"]
def paragraph5 : List String := ["א\"ר", "יצחק", "בר", "אבין", "הכי", "קאמר", "כל", "שאין", "לו", "תוך", "בכלי", "חרס", "כנגדו", "בכלי", "שטף", "אין", "לו", "אחורים", "לחליקה", "נטמא", "תוכו", "נטמא", "גבו", "נטמא", "גבו", "נטמא", "תוכו"]

def words : List String := paragraph4 ++ paragraph5
abbrev earthenImpure (hasInterior touched : Bool) := hasInterior && touched
abbrev spreads (rinsable hasInterior : Bool) := rinsable && !hasInterior

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-avin» then decide ((words.drop 17).take 3 = ["יצחק", "בר", "אבין"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yitzhak-b-avin» = true ∧
     (words.drop 5).take 11 = ["אית", "ליה", "תוך", "איטמי", "ליה", "לית", "ליה", "תוך", "לא", "איטמי", "ליה"]) ∧
    (earthenImpure i true = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yitzhak-b-avin» = true ∧
     (words.drop 35).take 8 = ["נטמא", "תוכו", "נטמא", "גבו", "נטמא", "גבו", "נטמא", "תוכו"]) ∧
    (spreads true i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.VesselWithoutInterior
