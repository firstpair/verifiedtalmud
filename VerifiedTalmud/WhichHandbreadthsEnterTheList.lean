import VerifiedTalmud.Catalog
/-! 26b:4–6. The qualification about direction from oven to wall supplies a dispute. Exclude disputed examples before testing the other criteria. For an undisputed example the subject must be scriptural, outside the sacred category, and lack an explicit measurement in the text. -/
namespace Talmud.WhichHandbreadthsEnterTheList
open Catalog

def paragraph4 : List String := ["השתא", "דאתית", "להכי", "הא", "נמי", "פלוגתא", "היא", "דקתני", "סיפא", "אמר", "ר'", "יהודה", "לא", "אמרו", "טפח", "אלא", "מן", "התנור", "ולכותל"]
def paragraph5 : List String := ["והאיכא", "מסגרת", "טפח", "בדכתיבן", "לא", "קא", "מיירי", "והאיכא", "כפורת", "טפח", "בקדשים", "לא", "קמיירי"]
def paragraph6 : List String := ["והאיכא", "דיה", "לקורה", "שהיא", "רחבה", "טפח", "בדרבנן", "לא", "קמיירי", "אלא", "בדכתיבן", "ולא", "מפרשי", "שיעורייהו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev candidate (disputed sacred biblical explicitSize : Bool) := !disputed && !sacred && biblical && !explicitSize

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (s b e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 4 = ["הא", "נמי", "פלוגתא", "היא"] ∧
     (words.drop 9).take 10 = ["אמר", "ר'", "יהודה", "לא", "אמרו", "טפח", "אלא", "מן", "התנור", "ולכותל"]) ∧
    (candidate true s b e = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> cases e <;> decide

theorem consequence (s b e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 7 = ["והאיכא", "מסגרת", "טפח", "בדכתיבן", "לא", "קא", "מיירי"] ∧
     (words.drop 29).take 3 = ["בקדשים", "לא", "קמיירי"] ∧
     (words.drop 38).take 8 = ["בדרבנן", "לא", "קמיירי", "אלא", "בדכתיבן", "ולא", "מפרשי", "שיעורייהו"]) ∧
    (candidate false s b e = true ↔ s = false ∧ b = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> cases e <;> decide

end Talmud.WhichHandbreadthsEnterTheList
