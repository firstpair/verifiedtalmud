import VerifiedTalmud.Catalog
import VerifiedTalmud.WatchMarkers
/-! 3a:10. Use the existing three-watch comparison for Rabbi Eliezer. Of the two placements of the same final sign in a twelve-unit night, only the all-ends reading puts it at twelve. Model the information problem in the all-ends reading. Treat the reported domestic sounds together as an available cue. They add information for a sleeper lacking a visual clock. -/
namespace Talmud.TheLastWatchInADarkHouse
open Catalog

def words : List String := ["למאי", "נפקא", "מינה", "למיקרי", "קריאת", "שמע", "למאן", "דגני", "בבית", "אפל", "ולא", "ידע", "זמן", "קריאת", "שמע", "אימת", "כיון", "דאשה", "מספרת", "עם", "בעלה", "ותינוק", "יונק", "משדי", "אמו", "ליקום", "וליקרי."]
def context3ap8 : List String := ["מאי", "קא", "חשיב", "רבי", "אליעזר", "אי", "תחלת", "משמרות", "קא", "חשיב", "תחלת", "משמרה", "ראשונה", "סימנא", "למה", "לי", "אורתא", "הוא", "אי", "סוף", "משמרות", "קא", "חשיב", "סוף", "משמרה", "אחרונה", "למה", "לי", "סימנא", "יממא", "הוא"]
def context3ap7 : List String := ["וסימן", "לדבר", "משמרה", "ראשונה", "חמור", "נוער", "שניה", "כלבים", "צועקים", "שלישית", "תינוק", "יונק", "משדי", "אמו", "ואשה", "מספרת", "עם", "בעלה."]
def context3ap9 : List String := ["אלא", "חשיב", "סוף", "משמרה", "ראשונה", "ותחלת", "משמרה", "אחרונה", "ואמצעית", "דאמצעיתא", "ואיבעית", "אימא", "כולהו", "סוף", "משמרות", "קא", "חשיב", "וכי", "תימא", "אחרונה", "לא", "צריך"]


open WatchMarkers
def cue (dark hears : Bool) := dark && hears

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context3ap8.drop 3).take 2 = ["רבי", "אליעזר"]) else
  false

theorem lastSign (n l : Nat) (ends : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context3ap7.drop 9).take 9 = ["שלישית", "תינוק", "יונק", "משדי", "אמו", "ואשה", "מספרת", "עם", "בעלה."] ∧
     (context3ap9.drop 12).take 5 = ["כולהו", "סוף", "משמרות", "קא", "חשיב"] ∧
     (words.drop 6).take 10 = ["למאן", "דגני", "בבית", "אפל", "ולא", "ידע", "זמן", "קריאת", "שמע", "אימת"]) ∧
    (watches «rabbi-eliezer-b-hyrcanus» n l → ((markers l ends).getLast? = some 12 ↔ ends = true)) := by
  refine ⟨by decide, ?_⟩
  intro h
  rw [duration h]
  cases ends <;> decide

theorem purpose (dark : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context3ap7.drop 9).take 9 = ["שלישית", "תינוק", "יונק", "משדי", "אמו", "ואשה", "מספרת", "עם", "בעלה."] ∧
     (words.drop 16).take 11 = ["כיון", "דאשה", "מספרת", "עם", "בעלה", "ותינוק", "יונק", "משדי", "אמו", "ליקום", "וליקרי."]) ∧
    (cue dark true ≠ cue dark false ↔ dark = true) := by
  refine ⟨by decide, ?_⟩
  cases dark <;> decide

end Talmud.TheLastWatchInADarkHouse
