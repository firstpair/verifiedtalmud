import VerifiedTalmud.Catalog
/-! 43a:6–7. No level is stated in this case. Rava objects that the mishna should have distinguished within the case of the house itself; the clause it does teach turns on a stated level. -/
namespace Talmud.ThisHouseFullClaim
open Catalog

def paragraph6 : List String := ["אין", "נשבעין", "אלא", "על", "דבר", "שבמדה", "ושבמשקל", "כו':", "אמר", "אביי", "לא", "שנו", "אלא", "דאמר", "ליה", "בית", "סתם", "אבל", "אמר", "ליה", "בית", "זה", "מלא", "ידיעא", "טענתיה"]
def paragraph7 : List String := ["א\"ל", "רבא", "אי", "הכי", "אדתני", "סיפא", "זה", "אומר", "עד", "הזיז", "וזה", "אומר", "עד", "החלון", "חייב", "ליפלוג", "וליתני", "בדידה", "במה", "דברים", "אמורים", "בבית", "מלא", "אבל", "בית", "זה", "מלא", "חייב"]

def words : List String := paragraph6 ++ paragraph7
abbrev definedClaim (thisHouse statedLevel : Bool) := thisHouse || statedLevel

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 9).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 26).take 1 = ["רבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 8 = ["אבל", "אמר", "ליה", "בית", "זה", "מלא", "ידיעא", "טענתיה"]) ∧
    (definedClaim t false = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 31).take 9 = ["זה", "אומר", "עד", "הזיז", "וזה", "אומר", "עד", "החלון", "חייב"]) ∧
    (definedClaim false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThisHouseFullClaim
