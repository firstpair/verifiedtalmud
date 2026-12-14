import VerifiedTalmud.Catalog
/-! 34b:1–2. Both fall on the fifteenth of the month. The flag marks the excluding word. Without it women would be obligated, though the command is bound to time. -/
namespace Talmud.FifteenthAndAppearance
open Catalog

def paragraph1 : List String := ["איצטריך", "סד\"א", "נילף", "חמשה", "עשר", "חמשה", "עשר", "מחג", "המצות", "מה", "להלן", "נשים", "חייבות", "אף", "כאן", "נשים", "חייבות", "צריכא"]
def paragraph2 : List String := ["והרי", "ראיה", "דמצות", "עשה", "שהזמן", "גרמא", "וטעמא", "דכתב", "רחמנא", "(שמות", "כג,", "יז)", "זכורך", "להוציא", "הנשים", "הא", "לאו", "הכי", "נשים", "חייבות"]

def words : List String := paragraph1 ++ paragraph2
abbrev womenObligated (verseExcludes : Bool) := !verseExcludes

theorem textualCase (a b : Nat) :
    ((words.drop 2).take 7 = ["נילף", "חמשה", "עשר", "חמשה", "עשר", "מחג", "המצות"]) ∧
    (a = 15 → b = 15 → a = b) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e : Bool) :
    ((words.drop 30).take 3 = ["זכורך", "להוציא", "הנשים"]) ∧
    (womenObligated e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.FifteenthAndAppearance
