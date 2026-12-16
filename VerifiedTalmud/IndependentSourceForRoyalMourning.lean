import VerifiedTalmud.Catalog
/-! 52b:11. Model only the objection from borrowing a shared practice. Without independent authority the common custom prompts the question. The source concerning the kings supplies independent authority even when the customs coincide. -/
namespace Talmud.IndependentSourceForRoyalMourning
open Catalog

def words : List String := ["דאי", "לא", "תימא", "הכי", "הא", "דתניא", "שורפין", "על", "המלכים", "ולא", "מדרכי", "האמורי", "היכי", "שרפינן", "והכתיב", "ובחקותיהם", "לא", "תלכו", "אלא", "כיון", "דכתיב", "שריפה", "באורייתא", "דכתיב", "(ירמיהו", "לד,", "ה)", "ובמשרפות", "אבותיך", "וגו'", "לאו", "מינייהו", "קא", "גמרינן", "והכא", "נמי", "כיון", "דכתיב", "סייף", "באורייתא", "לאו", "מינייהו", "קא", "גמרינן"]

abbrev objection143 (shared independent : Bool) := shared && !independent

def inPassage (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 24).take 1 = ["(ירמיהו"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «jeremiah» = true ∧
     (words.drop 6).take 6 = ["שורפין", "על", "המלכים", "ולא", "מדרכי", "האמורי"]) ∧
    (objection143 s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «jeremiah» = true ∧
     (words.drop 23).take 6 = ["דכתיב", "(ירמיהו", "לד,", "ה)", "ובמשרפות", "אבותיך"] ∧
     (words.drop 30).take 4 = ["לאו", "מינייהו", "קא", "גמרינן"]) ∧
    (objection143 s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.IndependentSourceForRoyalMourning
