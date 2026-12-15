import VerifiedTalmud.Catalog
/-! 19a:4–6. Distance means the required setback. Leave the choice of text unresolved. Allow different damage mechanisms to explain separate teaching. Moisture and heat supply that distinction even under identical rules. -/
namespace Talmud.LimeAndDistanceTwoPossibleReadings
open Catalog

def paragraph4 : List String := ["וסד", "בסיד:", "איבעיא", "להו", "וסד", "בסיד", "תנן", "או", "דילמא", "או", "סד", "בסיד", "תנן"]
def paragraph5 : List String := ["פשיטא", "דוסד", "בסיד", "תנן", "דאי", "סלקא", "דעתך", "דאו", "סד", "בסיד", "תנן", "אם", "כן", "ליערבינהו", "וליתנינהו"]
def paragraph6 : List String := ["דילמא", "משום", "דלא", "דמי", "האי", "היזיקא", "להאי", "היזיקא", "רישא", "היזיקא", "דמתונא", "סיפא", "היזיקא", "דהבלא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev sufficient (both distance lime : Bool) := if both then distance && lime else distance || lime
abbrev separate (differentRules differentDamage : Bool) := differentRules || differentDamage

theorem textualCase (d l : Bool) :
    ((words.drop 4).take 9 = ["וסד", "בסיד", "תנן", "או", "דילמא", "או", "סד", "בסיד", "תנן"]) ∧
    ((sufficient true d l ≠ sufficient false d l) ↔ d ≠ l) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases l <;> decide

theorem consequence (r : Bool) :
    ((words.drop 24).take 4 = ["אם", "כן", "ליערבינהו", "וליתנינהו"] ∧
     (words.drop 36).take 6 = ["רישא", "היזיקא", "דמתונא", "סיפא", "היזיקא", "דהבלא"]) ∧
    (separate r true = true ∧ separate false true = separate true false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LimeAndDistanceTwoPossibleReadings
