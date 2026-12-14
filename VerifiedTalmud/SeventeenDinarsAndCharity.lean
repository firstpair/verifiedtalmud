import VerifiedTalmud.Catalog
/-! 10a:8–10. Let t be the loss decreed, g the amount already given to charity and r the remainder. The paragraph states only the remainder of seventeen dinars. The flags record the shared word in the verse about charity and in the verse about idolatry. The verbal analogy needs both. -/
namespace Talmud.SeventeenDinarsAndCharity
open Catalog

def paragraph8 : List String := ["אמר", "להו", "רבן", "יוחנן", "בן", "זכאי", "לא", "תדחלון", "שיבסר", "דינרי", "גבייכו", "שקלינהו", "מינייכו", "אמרי", "ליה", "מנא", "ידעת", "אמר", "להו", "חלמא", "חזאי", "לכו", "אמרו", "ליה", "ואמאי", "לא", "אמרת", "לן", "[דניתבינהו]", "אמר", "להו", "אמינא", "כי", "היכי", "דתעבדו", "מצוה", "לשמה"]
def paragraph9 : List String := ["רב", "פפא", "הוה", "סליק", "בדרגא", "אישתמיט", "כרעיה", "בעי", "למיפל", "אמר", "השתא", "כן", "איחייב", "מאן", "דסני", "לן", "כמחללי", "שבתות", "וכעובדי", "עבודת", "כוכבים", "א\"ל", "חייא", "בר", "רב", "מדפתי", "לרב", "פפא", "שמא", "עני", "בא", "לידך", "ולא", "פרנסתו"]
def paragraph10 : List String := ["דתניא", "רבי", "יהושע", "בן", "קרחה", "אומר", "כל", "המעלים", "עיניו", "מן", "הצדקה", "כאילו", "עובד", "עבודת", "כוכבים", "כתיב", "הכא", "(דברים", "טו,", "ט)", "השמר", "לך", "פן", "יהיה", "דבר", "עם", "לבבך", "בליעל", "וכתיב", "התם", "(דברים", "יג,", "יד)", "יצאו", "אנשים", "בני", "בליעל", "מה", "להלן", "עבודת", "כוכבים", "אף", "כאן", "עבודת", "כוכבים"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev analogy (here there : Bool) := here && there

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 3).take 3 = ["יוחנן", "בן", "זכאי"]) else
  if p = «rav-pappa» then decide ((words.drop 37).take 4 = ["רב", "פפא", "הוה", "סליק"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 73).take 3 = ["יהושע", "בן", "קרחה"]) else
  false

theorem textualCase (g r t : Nat) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 8).take 2 = ["שיבסר", "דינרי"]) ∧
    (g + r = t → r = 17 → t - g = 17) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 77).take 9 = ["כל", "המעלים", "עיניו", "מן", "הצדקה", "כאילו", "עובד", "עבודת", "כוכבים"] ∧
     (words.drop 106).take 2 = ["בני", "בליעל"]) ∧
    (analogy a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SeventeenDinarsAndCharity
