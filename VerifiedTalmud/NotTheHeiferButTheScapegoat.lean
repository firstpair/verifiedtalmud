import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 42a:3–4. Not the strip of the red heifer but that of the scapegoat; the model marks the scapegoat true and the heifer false. One of the red heifer and one of the High Priest’s bull: exactly one is valid by a non-priest, though he did not know which. Plain Rabbi Yitzḥak is left unnamed. -/
namespace Talmud.NotTheHeiferButTheScapegoat
open Catalog

def paragraph3 : List String := ["אמר", "ליה", "ר'", "ירמיה", "מדיפתי", "לרבינא", "לא", "בפרה", "פליגי", "אלא", "בשעיר", "המשתלח", "פליגי", "וההוא", "יומא", "נח", "נפשיה", "דרביא", "בר", "קיסי", "ואנחו", "בה", "סימנא", "רביא", "קיסי", "מכפר", "כשעיר", "המשתלח"]
def paragraph4 : List String := ["אמר", "ר'", "יצחק", "שתי", "שחיטות", "שמעתי", "אחת", "של", "פרה", "ואחת", "של", "פרו", "אחת", "כשרה", "בזר", "ואחת", "פסולה", "בזר", "ולא", "ידענא", "הי", "מינייהו"]

def words : List String := paragraph3 ++ paragraph4
abbrev disputeAbout (heifer goat : Bool) : Bool := goat && !heifer
abbrev exactlyOneValid (a b : Bool) : Bool := a != b

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-of-difti» then decide ((words.drop 2).take 3 = ["ר'", "ירמיה", "מדיפתי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yirmeyah-of-difti» = true ∧
     (words.drop 6).take 7 = ["לא", "בפרה", "פליגי", "אלא", "בשעיר", "המשתלח", "פליגי"]) ∧
    (disputeAbout false true = true ∧ disputeAbout true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Bool) :
    (inPassage «rav-yirmeyah-of-difti» = true ∧
     (words.drop 40).take 6 = ["אחת", "כשרה", "בזר", "ואחת", "פסולה", "בזר"]) ∧
    (exactlyOneValid true false = true ∧ exactlyOneValid x x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.NotTheHeiferButTheScapegoat
