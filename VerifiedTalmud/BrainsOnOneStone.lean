import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 58a:3. Measure in kav. Doubling is shown only to fix the unit. Both figures are in kav for the same stone. -/
namespace Talmud.BrainsOnOneStone
open Catalog

def words : List String := ["אמר", "רבי", "אסי", "ארבעה", "קבין", "מוח", "נמצאו", "על", "אבן", "אחת", "עולא", "אמר", "תשעת", "קבין", "אמר", "רב", "כהנא", "ואיתימא", "שילא", "בר", "מרי", "מאי", "קראה", "(תהלים", "קלז,", "ח)", "בת", "בבל", "השדודה", "אשרי", "שישלם", "לך", "וגו'", "אשרי", "שיאחז", "ונפץ", "את", "עולליך", "אל", "הסלע:"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 2).take 1 = ["אסי"]) else
  if p = «ulla» then decide ((words.drop 10).take 1 = ["עולא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((words.drop 15).take 2 = ["רב", "כהנא"]) else
  if p = «sheila-b-mari» then decide ((words.drop 18).take 3 = ["שילא", "בר", "מרי"]) else
  false

theorem textualCase (a : Nat) :
    (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «sheila-b-mari» = true) ∧
    ((inPassage «rabbi-assi» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 3).take 7 = ["ארבעה", "קבין", "מוח", "נמצאו", "על", "אבן", "אחת"]) ∧
    (a = 4 → 2 * a = 8)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a u : Nat) :
    (participant «rav-kahana-unspecified-bavli» = true ∧
     participant «sheila-b-mari» = true) ∧
    ((inPassage «rabbi-assi» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 10).take 4 = ["עולא", "אמר", "תשעת", "קבין"]) ∧
    (a = 4 → u = 9 → u - a = 5 ∧ a < u)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BrainsOnOneStone
