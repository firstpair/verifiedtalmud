import VerifiedTalmud.Catalog
/-! 58b:1–3. Use the passage’s assumptions that night prevents recognition by sight and new wine lacks a distinctive smell. Exclude independent information. Compare direct contact with pouring without contact. Hold lack of intent fixed. -/
namespace Talmud.NewWinePouredAtNight
open Catalog

def paragraph1 : List String := ["מימר", "אמר", "סלקא", "דעתיה", "דרבנן", "כי", "הני", "שיכרא", "קא", "שתו", "אלא", "ודאי", "האי", "חמרא", "הוא", "ונסכיה", "מאן", "דשרי", "שפיר", "שרי", "מימר", "אמר", "ס\"ד", "דרבנן", "כי", "הני", "חמרא", "קא", "שתו", "וא\"ל", "לדידי", "תא", "אשקינן", "אלא", "ודאי", "שיכרא", "הוא", "קא", "שתו", "ולא", "נסכיה"]
def paragraph2 : List String := ["והא", "קא", "חזי", "בליליא", "והא", "קא", "מרח", "ליה", "בחדתא"]
def paragraph3 : List String := ["והא", "קא", "נגע", "ביה", "בנטלא", "וה\"ל", "מגע", "עובד", "כוכבים", "שלא", "בכוונה", "ואסור", "לא", "צריכא", "דקא", "מוריק", "אורוקי", "וה\"ל", "כחו", "שלא", "בכוונה", "וכל", "כחו", "שלא", "בכוונה", "לא", "גזרו", "ביה", "רבנן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev identified (night fresh : Bool) := !night || !fresh
abbrev barred (touch intentional : Bool) := touch || intentional

theorem textualCase (n f : Bool) :
    ((words.drop 41).take 9 = ["והא", "קא", "חזי", "בליליא", "והא", "קא", "מרח", "ליה", "בחדתא"]) ∧
    (identified n f = false ↔ n = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases f <;> decide

theorem consequence (t : Bool) :
    ((words.drop 56).take 6 = ["מגע", "עובד", "כוכבים", "שלא", "בכוונה", "ואסור"] ∧
     (words.drop 64).take 3 = ["דקא", "מוריק", "אורוקי"] ∧
     (words.drop 71).take 8 = ["וכל", "כחו", "שלא", "בכוונה", "לא", "גזרו", "ביה", "רבנן"]) ∧
    (barred t false = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.NewWinePouredAtNight
