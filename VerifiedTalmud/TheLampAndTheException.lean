import VerifiedTalmud.Catalog
/-! 14b:8–9. Hold fixed a source that can disqualify teruma. Test the stated exception for one awaiting sunset after immersion. Compare the proposed rabbinic explanation with a first degree requiring primary contact. Take disqualifying sources apart from the stated exception. Only the latter explanation discriminates between the metal lamp here and a lower source. This models the inference about Rabbi Akiva. -/
namespace Talmud.TheLampAndTheException
open Catalog

def paragraph8 : List String := ["דתנן", "כל", "הפוסל", "את", "התרומה", "מטמא", "משקין", "להיות", "תחלה", "חוץ", "מטבול", "יום"]
def paragraph9 : List String := ["אלא", "ש\"מ", "דאורייתא", "היא:"]
def context14bp6 : List String := ["אמר", "רבא", "ש\"מ", "קסבר", "ר\"ע", "טומאת", "משקין", "לטמא", "אחרים", "דאורייתא", "דאי", "ס\"ד", "דרבנן", "מכדי", "האי", "נר", "מאי", "קא", "מהניא", "להאי", "שמן", "אי", "לאיפסולי", "גופי'", "הא", "פסיל", "וקאי"]
def context14bp7 : List String := ["ממאי", "דילמא", "לטמא", "אחרים", "מדרבנן", "אי", "מדרבנן", "מאי", "איריא", "באב", "הטומאה", "אפילו", "בראשון", "ושני", "נמי", "תחלה", "הוי"]
def words : List String := paragraph8 ++ paragraph9

def firstByDecree (disqualifies immersed : Bool) := disqualifies && !immersed
def byOrigin (primary : Bool) := primary

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context14bp6.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-akiva» then decide ((context14bp6.drop 3).take 2 = ["קסבר", "ר\"ע"]) else
  false

theorem exception (d i : Bool) :
    ((words.drop 1).take 11 = ["כל", "הפוסל", "את", "התרומה", "מטמא", "משקין", "להיות", "תחלה", "חוץ", "מטבול", "יום"]) ∧
    (firstByDecree d i ≠ d ↔ d = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> decide

theorem discriminatingCase (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (context14bp7.drop 11).take 6 = ["אפילו", "בראשון", "ושני", "נמי", "תחלה", "הוי"] ∧
     (words.drop 12).take 4 = ["אלא", "ש\"מ", "דאורייתא", "היא:"]) ∧
    (firstByDecree true false ≠ byOrigin p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheLampAndTheException
