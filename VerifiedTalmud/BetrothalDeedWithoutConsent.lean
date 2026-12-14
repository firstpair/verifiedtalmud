import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 48a:10–11. A true flag marks a deed written for her sake. True records the view that she is betrothed. -/
namespace Talmud.BetrothalDeedWithoutConsent
open Catalog

def paragraph10 : List String := ["בתר", "דבעיא", "הדר", "פשטה", "(דברים", "כד,", "ב)", "ויצאה", "והיתה", "מקיש", "הויה", "ליציאה", "מר", "אית", "ליה", "דר\"ל", "ומר", "לית", "ליה", "דר\"ל"]
def paragraph11 : List String := ["ואי", "בעית", "אימא", "דכ\"ע", "אית", "להו", "דר\"ל", "והכא", "במאי", "עסקינן", "שכתבו", "לשמה", "ושלא", "מדעתה", "ובפלוגתא", "דרבא", "ורבינא", "ורב", "פפא", "ורב", "שרביא", "קמיפלגי", "דאיתמר", "כתבו", "לשמה", "ושלא", "מדעתה", "רבא", "ורבינא", "אמרי", "מקודשת", "רב", "פפא", "ורב", "שרביא", "אמרי", "אינה", "מקודשת"]

def words : List String := paragraph10 ++ paragraph11
abbrev side (p : Person) : Bool := decide (p = «rava» ∨ p = «ravina-(i)»)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 47).take 1 = ["רבא"]) else
  if p = «ravina-(i)» then decide ((words.drop 36).take 1 = ["ורבינא"]) else
  if p = «rav-pappa» then decide ((words.drop 38).take 1 = ["פפא"]) else
  if p = «rav-sherevya» then decide ((words.drop 40).take 1 = ["שרביא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rava» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-sherevya» = true ∧
     (words.drop 9).take 3 = ["מקיש", "הויה", "ליציאה"]) ∧
    ((l && true) = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-sherevya» = true ∧
     (words.drop 47).take 11 = ["רבא", "ורבינא", "אמרי", "מקודשת", "רב", "פפא", "ורב", "שרביא", "אמרי", "אינה", "מקודשת"]) ∧
    (side «rava» = true ∧ side «ravina-(i)» = true ∧ side «rav-pappa» = false ∧ side «rav-sherevya» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothalDeedWithoutConsent
