import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 155b:1–2. The flag marks feed that is not yet fit to eat, such as hard gourds or a hard carcass. The Gemara limits it to rotten straw and to fodder for young animals, so it does not refute Rav Yehuda. -/
namespace Talmud.StrawAndFodderOnShabbat
open Catalog

def paragraph1 : List String := ["את", "הדלועין", "לפני", "הבהמה", "ואת", "הנבלה", "לפני", "הכלבים", "מאי", "לאו", "דלועין", "דומיא", "דנבלה", "מה", "נבלה", "דרכיכא", "אף", "דלועין", "דרכיכי", "אלמא", "טרחינן", "באוכלא", "ותיובתא", "דרב", "יהודה", "אמר", "לך", "רב", "יהודה", "לא", "נבלה", "דומיא", "דדלועין", "מה", "דלועין", "דאשוני", "אף", "נבלה", "דאשונא", "והיכי", "משכחת", "לה", "בבשר", "פילי", "א\"נ", "בגורייאתא", "זוטרי"]
def paragraph2 : List String := ["תא", "שמע", "דתני", "רב", "חנן", "מנהרדעא", "מפרכינן", "תבן", "ואספסתא", "ומערבין", "אלמא", "טרחינן", "באוכלא", "תבן", "בתיבנא", "סריא", "אספסתא", "בעילי", "זוטרי:"]

def words : List String := paragraph1 ++ paragraph2
abbrev exertionAllowed (notYetFit : Bool) := notYetFit

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 27).take 2 = ["רב", "יהודה"]) else
  if p = «rav-hanan-of-nehardea» then decide ((words.drop 51).take 2 = ["חנן", "מנהרדעא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-hanan-of-nehardea» = true ∧
     (words.drop 33).take 6 = ["מה", "דלועין", "דאשוני", "אף", "נבלה", "דאשונא"]) ∧
    (exertionAllowed h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-hanan-of-nehardea» = true ∧
     (words.drop 53).take 4 = ["מפרכינן", "תבן", "ואספסתא", "ומערבין"]) ∧
    (exertionAllowed false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StrawAndFodderOnShabbat
