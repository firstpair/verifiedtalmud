import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 90b:19–21. The view he cites forbids the nerve of one thigh only. The first flag is doubt over which thigh; the second, nerves that were identified and later mixed up. Both are burned when they were identified and then mixed, even without doubt over the law. -/
namespace Talmud.SciaticNervesIdentifiedThenMixed
open Catalog

def paragraph19 : List String := ["ואמר", "רב", "חסדא", "לא", "נצרכא", "אלא", "לגיד", "הנשה", "ואליבא", "דרבי", "יהודה", "דאמר", "אינו", "נוהג", "אלא", "באחת"]
def paragraph20 : List String := ["אי", "אמרת", "בשלמא", "ספוקי", "מספקא", "ליה", "שפיר", "אלא", "אי", "אמרת", "מיפשט", "פשיטא", "ליה", "דהיתירא", "ליכליה", "דאיסורא", "לשדייה"]
def paragraph21 : List String := ["אמר", "רב", "איקא", "בר", "חנינא", "לעולם", "אימא", "לך", "מיפשט", "פשיטא", "ליה", "והכא", "במאי", "עסקינן", "כשהוכרו", "ולבסוף", "נתערבו"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev burnBoth (uncertainWhichThigh identifiedThenMixed : Bool) := uncertainWhichThigh || identifiedThenMixed

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((paragraph19.drop 9).take 2 = ["דרבי", "יהודה"]) else
  if p = «rav-ika-b-hanina» then decide ((paragraph21.drop 1).take 4 = ["רב", "איקא", "בר", "חנינא"]) else
  false

theorem textualCase  :
    (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rav-ika-b-hanina» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     (words.drop 3).take 5 = ["לא", "נצרכא", "אלא", "לגיד", "הנשה"]) ∧
    (burnBoth true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rav-ika-b-hanina» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     (words.drop 47).take 3 = ["כשהוכרו", "ולבסוף", "נתערבו"]) ∧
    (burnBoth false true = true ∧ burnBoth false false = false ∧ burnBoth u true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.SciaticNervesIdentifiedThenMixed
