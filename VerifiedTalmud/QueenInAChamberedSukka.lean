import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3a:1. The first flag marks a small sukka, the second a large sukka divided into small chambers. A queen does not sit in a plain small sukka. The queen’s sukka was made of small chambers, so she did sit in a small chamber. -/
namespace Talmud.QueenInAChamberedSukka
open Catalog

def words : List String := ["משום", "אוירא", "אלא", "למאן", "דאמר", "בסוכה", "קטנה", "מחלוקת", "וכי", "דרכה", "של", "מלכה", "לישב", "בסוכה", "קטנה", "אמר", "רבה", "בר", "רב", "אדא", "לא", "נצרכה", "אלא", "לסוכה", "העשויה", "קיטוניות", "קיטוניות"]

abbrev queenWouldSit (smallSukka chambered : Bool) := !smallSukka || chambered

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-adda» then decide ((words.drop 16).take 4 = ["רבה", "בר", "רב", "אדא"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-rav-adda» = true ∧
     (words.drop 8).take 7 = ["וכי", "דרכה", "של", "מלכה", "לישב", "בסוכה", "קטנה"]) ∧
    (queenWouldSit true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-rav-adda» = true ∧
     (words.drop 23).take 4 = ["לסוכה", "העשויה", "קיטוניות", "קיטוניות"]) ∧
    (queenWouldSit true true = true ∧ queenWouldSit false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.QueenInAChamberedSukka
