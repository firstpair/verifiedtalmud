import VerifiedTalmud.Catalog
/-! 86b:18–19. The first flag marks that he gained wealth from his office, the second that he came to harm in it. He entered empty-handed and unharmed, and leaving as he entered means neither happened. Rav said this when he went out to judge. Rava said the same of himself: that he went to judge of his own will and would return home with nothing gained; leaving without gain, he leaves as he entered when no harm befalls him. -/
namespace Talmud.LeavingOfficeAsOneEntered
open Catalog

def paragraph18 : List String := ["שלות", "רשעים", "סופה", "תקלה", "והרשות", "מקברת", "את", "בעליה", "ערום", "נכנס", "לה", "וערום", "יצא", "ממנה", "ולואי", "שתהא", "יציאה", "כביאה", "רב", "כי", "הוה", "נפיק", "למידן", "דינא", "אמר", "הכי", "בצבו", "נפשיה", "לקטלא", "נפיק", "וצבו", "ביתיה", "לית", "הוא", "עביד", "וריקן", "לביתיה", "אזיל", "ולואי", "שתהא", "ביאה", "כיציאה"]
def paragraph19 : List String := ["רבא", "כי", "הוה", "נפיק", "לדינא", "אמר", "הכי"]

def words : List String := paragraph18 ++ paragraph19
abbrev leavesAsEntered (gainedWealth harmed : Bool) : Bool := !gainedWealth && !harmed

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 18).take 4 = ["רב", "כי", "הוה", "נפיק"]) else
  if p = «rava» then decide ((words.drop 42).take 4 = ["רבא", "כי", "הוה", "נפיק"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 4 = ["ולואי", "שתהא", "יציאה", "כביאה"]) ∧
    (leavesAsEntered false h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     (words.drop 42).take 7 = ["רבא", "כי", "הוה", "נפיק", "לדינא", "אמר", "הכי"]) ∧
    (leavesAsEntered g false = !g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.LeavingOfficeAsOneEntered
