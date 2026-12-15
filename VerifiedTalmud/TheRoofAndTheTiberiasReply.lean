import VerifiedTalmud.Catalog
/-! 39a:5–7. Test the proposed dirt concern alone. The reply assumes no loose earth on the typical roof. The reply concerns the earlier solar-derivative clause. Rabbi Yosei treats the springs as a fire derivative, removing that premise. -/
namespace Talmud.TheRoofAndTheTiberiasReply
open Catalog

def paragraph5 : List String := ["מיתיבי", "רשב\"ג", "אומר", "מגלגלין", "ביצה", "על", "גבי", "גג", "רותח", "ואין", "מגלגלין", "ביצה", "על", "גבי", "סיד", "רותח", "בשלמא", "למאן", "דאמר", "גזרה", "שמא", "יטמין", "ברמץ", "ליכא", "למיגזר", "אלא", "למאן", "דאמר", "מפני", "שמזיז", "עפר", "ממקומו", "ליגזר", "סתם", "גג", "לית", "ביה", "עפר"]
def paragraph6 : List String := ["ת\"ש", "מעשה", "שעשו", "אנשי", "טבריא", "והביאו", "סילון", "של", "צונן", "לתוך", "אמה", "של", "חמין", "וכו'", "בשלמא", "למאן", "דאמר", "גזרה", "שמא", "יטמין", "ברמץ", "היינו", "דדמיא", "להטמנה", "אלא", "למאן", "דאמר", "מפני", "שמזיז", "עפר", "ממקומו", "מאי", "איכא", "למימר"]
def paragraph7 : List String := ["מי", "סברת", "מעשה", "טבריא", "אסיפא", "קאי", "ארישא", "קאי", "לא", "יפקיענה", "בסודרין", "ור'", "יוסי", "מתיר", "והכי", "קאמרי", "ליה", "רבנן", "לר'", "יוסי", "הא", "מעשה", "דאנשי", "טבריא", "דתולדות", "חמה", "הוא", "ואסרי", "להו", "רבנן", "אמר", "להו", "ההוא", "תולדות", "אור", "הוא", "דחלפי", "אפיתחא", "דגיהנם"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev dirtObjection (loose moves : Bool) := loose && moves
abbrev counterexample (solar banned : Bool) := solar && banned

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 1).take 1 = ["רשב\"ג"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 83).take 2 = ["ור'", "יוסי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 6 = ["מגלגלין", "ביצה", "על", "גבי", "גג", "רותח"] ∧
     (words.drop 33).take 5 = ["סתם", "גג", "לית", "ביה", "עפר"]) ∧
    (dirtObjection false m = false ∧ dirtObjection true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 78).take 2 = ["ארישא", "קאי"] ∧
     (words.drop 96).take 6 = ["דתולדות", "חמה", "הוא", "ואסרי", "להו", "רבנן"] ∧
     (words.drop 104).take 4 = ["ההוא", "תולדות", "אור", "הוא"]) ∧
    (counterexample s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheRoofAndTheTiberiasReply
