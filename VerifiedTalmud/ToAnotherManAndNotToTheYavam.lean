import VerifiedTalmud.Catalog
/-! 5b:8–9. The first flag says she became forbidden to her husband, the second that the man is the yavam. “To another man”, not to the yavam: she may marry anyone else, but not him. Releases are numbered: 1 a bill of divorce, 2 ḥalitza. Had the husband been alive she would need a divorce though forbidden to him; now that he died she likewise needs ḥalitza. -/
namespace Talmud.ToAnotherManAndNotToTheYavam
open Catalog

def paragraph8 : List String := ["אמר", "רב", "יוסף", "אמר", "קרא", "(דברים", "כד,", "ב)", "ויצאה", "מביתו", "והלכה", "והיתה", "לאיש", "אחר", "לאיש", "אחר", "ולא", "ליבם"]
def paragraph9 : List String := ["א\"ל", "אביי", "אלא", "מעתה", "חליצה", "נמי", "לא", "תיבעי", "א\"ל", "אילו", "איתיה", "לבעל", "מי", "לא", "בעיא", "גט", "השתא", "נמי", "תיבעי", "חליצה"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayMarry (forbiddenToHusband isYavam : Bool) : Bool := !(forbiddenToHusband && isYavam)
abbrev release (husbandAlive forbiddenToHusband : Bool) : Nat := if husbandAlive && forbiddenToHusband then 1 else if forbiddenToHusband then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 19).take 3 = ["אביי", "אלא", "מעתה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 4 = ["לאיש", "אחר", "ולא", "ליבם"]) ∧
    (mayMarry true true = false ∧ mayMarry true false = true ∧ mayMarry false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 34).take 4 = ["השתא", "נמי", "תיבעי", "חליצה"]) ∧
    (release true true = 1 ∧ release false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ToAnotherManAndNotToTheYavam
