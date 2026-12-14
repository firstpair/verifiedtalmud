import VerifiedTalmud.Catalog
/-! 119b:13–16. Lengths are counted in needle-lengths. The Gemara concludes that beyond the needle there must be as much again as the needle, so the extra equals the needle and the whole is two needle-lengths. The first flag marks a customer who is particular about such scraps, the second a thread shorter than needed to sew. Such a thread is the customer’s only if he is particular; a full sewing length is always his. -/
namespace Talmud.NeedleLengthBeyondTheNeedle
open Catalog

def paragraph13 : List String := ["החייט", "ששייר", "(מן)", "[את]", "החוט", "כו':", "וכמה", "לתפור", "אמר", "רב", "אסי", "מלא", "מחט", "חוץ", "למחט", "איבעיא", "להו", "מלא", "מחט", "וחוץ", "למחט", "כמלא", "מחט", "או", "דלמא", "מלא", "מחט", "וחוץ", "למחט", "משהו"]
def paragraph14 : List String := ["ת\"ש", "דתניא", "החייט", "ששייר", "את", "החוט", "פחות", "מכדי", "לתפור", "בו", "ומטלית", "שהיא", "פחותה", "משלש", "על", "שלש", "בזמן", "שבעל", "הבית", "מקפיד", "עליהן", "הרי", "אלו", "של", "בעל", "הבית", "אין", "בעל", "הבית", "מקפיד", "עליהן", "הרי", "אלו", "שלו"]
def paragraph15 : List String := ["אי", "אמרת", "בשלמא", "מלא", "מחט", "וחוץ", "למחט", "כמלא", "מחט", "פחות", "מכאן", "חזי", "לסיכתא", "אלא", "אי", "אמרת", "מלא", "מחט", "וחוץ", "למחט", "משהו", "פחות", "מכאן", "למאי", "חזי"]
def paragraph16 : List String := ["אלא", "ש\"מ", "מלא", "מחט", "וחוץ", "למחט", "כמלא", "מחט", "שמע", "מינה:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev threadNeeded (needle extra : Nat) : Nat := needle + extra
abbrev ownerKeeps (particular shorterThanSewing : Bool) := !shorterThanSewing || particular

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 8).take 5 = ["אמר", "רב", "אסי", "מלא", "מחט"]) else
  false

theorem textualCase (n e : Nat) :
    (inPassage «rav-assi» = true ∧
     (words.drop 11).take 4 = ["מלא", "מחט", "חוץ", "למחט"]) ∧
    (n = e → threadNeeded n e = 2 * n) := by
  refine ⟨by decide, ?_⟩
  unfold threadNeeded
  omega

theorem consequence (s : Bool) :
    (inPassage «rav-assi» = true ∧
     (words.drop 46).take 10 = ["בזמן", "שבעל", "הבית", "מקפיד", "עליהן", "הרי", "אלו", "של", "בעל", "הבית"]) ∧
    (ownerKeeps true s = true ∧ ownerKeeps false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NeedleLengthBeyondTheNeedle
