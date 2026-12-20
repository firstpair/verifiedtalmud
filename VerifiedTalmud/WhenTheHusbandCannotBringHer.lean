import VerifiedTalmud.Catalog
/-! 38b:15. Assume the proceeding requires the husband himself to bring her. If he has died before the test, a willingness to proceed cannot satisfy the missing condition. Compare Beit Hillel’s condition of drinking with the standing of a document treated as collected by Beit Shammai. Hold the test unavailable and all independent defenses absent. -/
namespace Talmud.WhenTheHusbandCannotBringHer
open Catalog

def words : List String := ["או", "שותות", "(במדבר", "ה,", "טו)", "והביא", "האיש", "את", "אשתו", "אמר", "רחמנא", "וליכא", "אלא", "מתוך", "שלא", "שותות", "לא", "נוטלות", "כתובתן"]
def context38bp14 : List String := ["ומנא", "תימרא", "דתנן", "מתו", "בעליהן", "עד", "שלא", "שתו", "ב\"ש", "אומרים", "נוטלות", "כתובתן", "ואינן", "שותות", "וב\"ה", "אומרים", "או", "שותות", "או", "לא", "נוטלות", "כתובתן"]
def context38bp16 : List String := ["והא", "הכא", "דספק", "הוא", "ספק", "זנאי", "ספק", "לא", "זנאי", "וקאתי", "ספק", "ומוציא", "מידי", "ודאי", "אלא", "ש\"מ", "שטר", "העומד", "לגבות", "כגבוי", "דמי"]


def mayDrink (alive brought : Bool) := alive && brought
def receives (paidInLaw drinks : Bool) := paidInLaw || drinks

theorem missingCondition (ready : Bool) :
    ((context38bp14.drop 3).take 5 = ["מתו", "בעליהן", "עד", "שלא", "שתו"] ∧
     (words.drop 5).take 7 = ["והביא", "האיש", "את", "אשתו", "אמר", "רחמנא", "וליכא"]) ∧
    (mayDrink false ready = false ∧ (mayDrink true ready ≠ mayDrink false ready ↔ ready = true)) := by
  refine ⟨by decide, ?_⟩
  cases ready <;> decide

theorem twoStartingPositions (credited ready : Bool) :
    ((context38bp14.drop 10).take 4 = ["נוטלות", "כתובתן", "ואינן", "שותות"] ∧
     (context38bp16.drop 16).take 5 = ["שטר", "העומד", "לגבות", "כגבוי", "דמי"] ∧
     (words.drop 13).take 6 = ["מתוך", "שלא", "שותות", "לא", "נוטלות", "כתובתן"]) ∧
    (receives credited (mayDrink false ready) = true ↔ credited = true) := by
  refine ⟨by decide, ?_⟩
  cases credited <;> cases ready <;> decide

end Talmud.WhenTheHusbandCannotBringHer
