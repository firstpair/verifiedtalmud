import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 81b:11. The flags mark drinking vinegar at the outset, in a large amount, and diluted. His three protests exclude each of them. They diluted the vinegar and drank it, so the third flag is true whatever the other two are. -/
namespace Talmud.VinegarRulingMisapplied
open Catalog

def words : List String := ["דרש", "רב", "גידל", "בר", "מנשה", "מבירי", "דנרש", "אין", "הלכה", "כרבי", "לשנה", "נפקי", "כולי", "עלמא", "מזגו", "ושתו", "חלא", "שמע", "רב", "גידל", "ואיקפד", "אמר", "אימר", "דאמרי", "אנא", "דיעבד", "לכתחלה", "מי", "אמרי", "אימר", "דאמרי", "אנא", "פורתא", "טובא", "מי", "אמרי", "אימר", "דאמרי", "אנא", "חי", "מזוג", "מי", "אמרי"]

abbrev covered (atOutset largeAmount diluted : Bool) := !atOutset && !largeAmount && !diluted

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel-b-menashya» then decide ((words.drop 2).take 3 = ["גידל", "בר", "מנשה"]) else
  if p = «rabi» then decide ((words.drop 9).take 1 = ["כרבי"]) else
  false

theorem textualCase (a m d : Bool) :
    (inPassage «rav-giddel-b-menashya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 7).take 3 = ["אין", "הלכה", "כרבי"]) ∧
    (covered a m d = true ↔ a = false ∧ m = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> cases d <;> decide

theorem consequence (a m : Bool) :
    (inPassage «rav-giddel-b-menashya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 14).take 3 = ["מזגו", "ושתו", "חלא"] ∧
     (words.drop 39).take 4 = ["חי", "מזוג", "מי", "אמרי"]) ∧
    (covered a m true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> decide

end Talmud.VinegarRulingMisapplied
