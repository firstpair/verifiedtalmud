import VerifiedTalmud.Catalog
/-! 64a:5–7. Count each occurrence of the word as one. A true flag marks the time of the paschal offering. Rabbi Yehuda’s reading of the same word for the daily offering is in the first paragraph. -/
namespace Talmud.MySacrificeTwice
open Catalog

def paragraph5 : List String := ["רבי", "יהודה", "אומר", "אף", "התמיד", "וכו':", "מאי", "טעמא", "דרבי", "יהודה", "אמר", "לך", "(שמות", "כג,", "יח)", "זבחי", "זבח", "המיוחד", "לי", "ומאי", "ניהו", "תמיד:"]
def paragraph6 : List String := ["ר\"ש", "אומר", "הפסח", "בארבעה", "עשר", "וכו':", "מ\"ט", "דר\"ש", "דכתיב", "זבחי", "זבחי", "תרי", "זמני", "קרי", "ביה", "זבח", "זבחיי"]
def paragraph7 : List String := ["למאי", "הלכתא", "פלגינהו", "רחמנא", "מהדדי", "ולא", "כתב", "זבחיי", "למימר", "בזמן", "דאיכא", "זבח", "לא", "מחייב", "אזבחיי", "בזמן", "דליכא", "זבח", "מחייב", "אזבחיי:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev liableForOtherOfferings (paschalTime : Bool) := !paschalTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 4 = ["זבחי", "זבחי", "תרי", "זמני"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 48).take 11 = ["בזמן", "דאיכא", "זבח", "לא", "מחייב", "אזבחיי", "בזמן", "דליכא", "זבח", "מחייב", "אזבחיי:"]) ∧
    (liableForOtherOfferings t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.MySacrificeTwice
