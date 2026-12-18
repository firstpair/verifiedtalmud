import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 87a:8–9. Rabbi Ela: the measure belongs to the middleman. The flag says whether it was filled. The buyer. -/
namespace Talmud.TheBrokersMeasure
open Catalog

def paragraph8 : List String := ["גמ׳", "הא", "מדה", "דמאן", "אילימא", "מדה", "דלוקח", "עד", "שלא", "נתמלאת", "מדה", "למוכר", "מדה", "דלוקח", "היא", "ואלא", "מדה", "דמוכר", "משנתמלאת", "מדה", "ללוקח", "מדה", "דמוכר", "היא"]
def paragraph9 : List String := ["אמר", "ר'", "אלעא", "במדת", "סרסור", "והא", "מדקתני", "סיפא", "ואם", "היה", "סרסור", "ביניהם", "נשברה", "החבית", "נשברה", "לסרסור", "מכלל", "דרישא", "לאו", "בסרסור", "עסקינן", "רישא", "מדה", "בלא", "סרסור", "סיפא", "בסרסור", "עצמו:"]

def words : List String := paragraph8 ++ paragraph9
abbrev loser2264 (filled : Bool) : String := if filled then "buyer" else "seller"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilaa» then decide ((words.drop 25).take 2 = ["ר'", "אלעא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ilaa» = true ∧
     (words.drop 7).take 5 = ["עד", "שלא", "נתמלאת", "מדה", "למוכר"]) ∧
    (loser2264 false = "seller") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ilaa» = true ∧
     (words.drop 18).take 3 = ["משנתמלאת", "מדה", "ללוקח"]) ∧
    (loser2264 true = "buyer") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheBrokersMeasure
