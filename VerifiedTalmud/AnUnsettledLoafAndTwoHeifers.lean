import VerifiedTalmud.Catalog
/-! 23b:10, 23b:11–12, 23b:13. Rav Huna’s rule had raised a practical difficulty. For Rabbi Zeira’s final question using Rabbi Yehuda’s stage of dough, distinguish uncertainty between two kinds from independent status. Only the latter fails the disjunctive vow test. The text leaves the classification unresolved. Compare only the red heifer and the heifer of the unidentified slayer, restricting methods to the two named. Changing either variable alone flips fitness, while changing both preserves it. Extend every permission of the second heifer to the first. The next page’s appeal to a binding statute blocks exactly one extra case. -/
namespace Talmud.AnUnsettledLoafAndTwoHeifers
open Catalog

def paragraph10 : List String := ["סוף", "סוף", "הא", "לא", "ידע", "האי", "גברא", "אי", "חמץ", "הוא", "דליתי", "מצה", "אי", "מצה", "הוא", "דליתי", "חמץ", "לא", "צריכא", "דלא", "אמר", "לפטור", "מיפק", "גברא", "ידי", "נדרו", "נפיק", "או", "לא", "נפיק", "תיקו:"]
def paragraph11 : List String := ["מתני׳", "כשר", "בפרה", "פסול", "בעגלה", "כשר", "בעגלה", "פסול", "בפרה:"]
def paragraph12 : List String := ["גמ׳", "תנו", "רבנן", "פרה", "בשחיטה", "כשרה", "בעריפה", "פסולה", "עגלה", "בעריפה", "כשרה", "בשחיטה", "פסולה", "נמצאת", "כשר", "בפרה", "פסול", "בעגלה", "כשר", "בעגלה", "פסול", "בפרה"]
def paragraph13 : List String := ["ותהא", "פרה", "כשרה", "בעריפה", "מק\"ו", "ומה", "עגלה", "שלא", "הוכשרה", "בשחיטה", "הוכשרה", "בעריפה", "פרה", "שהוכשרה", "בשחיטה", "אינה", "דין", "שהוכשרה", "בעריפה"]
def context23bp3 : List String := ["בעי", "רבי", "זירא", "האומר", "הרי", "עלי", "לחמי", "תודה", "מן", "החמץ", "או", "מן", "המצה", "והביא", "שיאור", "מהו"]
def context23bp7 : List String := ["אלא", "דרבי", "יהודה", "לרבי", "יהודה", "מאי", "ספיקא", "הויא", "ונפיק", "ממה", "נפשך", "או", "דלמא", "בריה", "הוא", "ולא", "נפיק"]
def context23bp8 : List String := ["והאמר", "רב", "הונא", "האומר", "הרי", "עלי", "לחמי", "תודה", "מביא", "תודה", "ולחמה", "וכיון", "דאיחייב", "ליה", "בתודה", "ולחמה", "הא", "לא", "ידע", "האי", "גברא", "אי", "חמץ", "הוא", "דליתי", "מצה", "אי", "מצה", "הוא", "דליתי", "חמץ"]
def context24ap1 : List String := ["אמר", "קרא", "ושחט", "וחוקה", "בשחיטה", "אין", "בעריפה", "לא"]
def context23bp9 : List String := ["לא", "צריכא", "דאמר", "הרי", "עלי", "חלה", "לפטור", "תודתו", "של", "פלוני"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13

inductive Loaf where
  | leavened | unleavened | independent
  deriving DecidableEq
def covers (l : Loaf) := l = .leavened ∨ l = .unleavened
def fit (red neckBreaking : Bool) := red != neckBreaking

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context23bp3.drop 1).take 2 = ["רבי", "זירא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context23bp7.drop 3).take 2 = ["לרבי", "יהודה"]) else
  if p = «rav-huna» then decide ((context23bp8.drop 0).take 3 = ["והאמר", "רב", "הונא"]) else
  false

theorem unresolved (l : Loaf) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-huna» = true ∧
     (context23bp9.drop 5).take 5 = ["חלה", "לפטור", "תודתו", "של", "פלוני"] ∧
     (words.drop 19).take 12 = ["דלא", "אמר", "לפטור", "מיפק", "גברא", "ידי", "נדרו", "נפיק", "או", "לא", "נפיק", "תיקו:"]) ∧
    (covers l ↔ l ≠ .independent) := by
  refine ⟨by decide, ?_⟩
  cases l <;> simp [covers]

theorem exchange (red method : Bool) :
    ((words.drop 32).take 4 = ["כשר", "בפרה", "פסול", "בעגלה"] ∧
     (words.drop 43).take 10 = ["פרה", "בשחיטה", "כשרה", "בעריפה", "פסולה", "עגלה", "בעריפה", "כשרה", "בשחיטה", "פסולה"]) ∧
    (fit red method ≠ fit (!red) method ∧ fit red method ≠ fit red (!method) ∧ fit red method = fit (!red) (!method)) := by
  refine ⟨by decide, ?_⟩
  cases red <;> cases method <;> decide

theorem objection (m : Bool) :
    ((context24ap1.drop 2).take 6 = ["ושחט", "וחוקה", "בשחיטה", "אין", "בעריפה", "לא"] ∧
     (words.drop 62).take 5 = ["ותהא", "פרה", "כשרה", "בעריפה", "מק\"ו"]) ∧
    (((fit true m || fit false m) ≠ fit true m) ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AnUnsettledLoafAndTwoHeifers
