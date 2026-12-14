import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 74b:12–13. The first flag marks meat that reddened. The second marks the stricter view, which forbids even when it did not; Ravina, who holds it, is not linked. The first flag marks vinegar already used once. Weak vinegar that was never used keeps its strength and may be used. -/
namespace Talmud.VinegarThatHeldMeat
open Catalog

def paragraph12 : List String := ["האי", "אומצא", "דאסמיק", "חלייה", "אסיר", "לא", "אסמיק", "חלייה", "שרי", "רבינא", "אמר", "אפילו", "לא", "אסמיק", "נמי", "חלייה", "אסיר", "אי", "אפשר", "דלית", "בה", "שורייקי", "דמא", "אמר", "ליה", "מר", "בר", "אמימר", "לרב", "אשי", "אבא", "מגמע", "ליה", "גמועי", "איכא", "דאמרי", "רב", "אשי", "גופיה", "מגמע", "ליה", "גמועי"]
def paragraph13 : List String := ["אמר", "ליה", "מר", "בר", "אמימר", "לרב", "אשי", "אבא", "האי", "חלא", "דחליט", "ביה", "חדא", "זימנא", "תו", "לא", "תאני", "חליט", "ביה", "מאי", "שנא", "מחלא", "מתמהא", "דחלטינן", "ביה", "התם", "איתיה"]

def words : List String := paragraph12 ++ paragraph13
abbrev vinegarForbidden (meatReddened stricterView : Bool) := meatReddened || stricterView
abbrev mayScald (usedOnce strengthIntact : Bool) := !usedOnce && strengthIntact

def inPassage (p : Person) : Bool :=
  if p = «mar-b-ameimar» then decide ((words.drop 25).take 3 = ["מר", "בר", "אמימר"]) else
  if p = «rav-ashi» then decide ((words.drop 28).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «mar-b-ameimar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 5 = ["האי", "אומצא", "דאסמיק", "חלייה", "אסיר"]) ∧
    (vinegarForbidden r false = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (u : Bool) :
    (inPassage «mar-b-ameimar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 56).take 5 = ["תו", "לא", "תאני", "חליט", "ביה"]) ∧
    (mayScald u true = true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.VinegarThatHeldMeat
