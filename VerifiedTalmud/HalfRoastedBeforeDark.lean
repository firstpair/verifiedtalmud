import VerifiedTalmud.Catalog
/-! 41b:8–9, 41b:10–11. Fix an olive bulk of underdone meat. The first extension would forbid both periods under this specific warning. The reversed proposal would retain only daytime. Limit the specific negative warning to the period of the positive command. This rejects the reversed proposal in both periods and the broad one precisely before dark. No permission from other rules is inferred. -/
namespace Talmud.HalfRoastedBeforeDark
open Catalog

def paragraph8 : List String := ["תניא", "אידך", "יכול", "אכל", "כזית", "נא", "מבעוד", "יום", "יהא", "חייב", "ודין", "הוא", "ומה", "בשעה", "שישנו", "בקום", "אכול", "צלי", "ישנו", "בבל", "תאכל", "נא", "בשעה", "שאינו", "בקום", "אכול", "צלי", "אינו", "דין", "שישנו", "בבל", "תאכל", "נא"]
def paragraph9 : List String := ["או", "לא", "בשעה", "שאינו", "בקום", "אכול", "צלי", "ישנו", "בבל", "תאכל", "נא", "בשעה", "שישנו", "בקום", "אכול", "צלי", "אינו", "בבל", "תאכל", "נא"]
def paragraph10 : List String := ["ואל", "תתמה", "שהרי", "הותר", "מכללו", "אצל", "צלי"]
def paragraph11 : List String := ["תלמוד", "לומר", "(שמות", "יב,", "ט)", "אל", "תאכלו", "ממנו", "נא", "ובשל", "מבושל", "במים", "כי", "אם", "צלי", "אש", "שאין", "תלמוד", "לומר", "כי", "אם", "צלי", "אש", "ומה", "תלמוד", "לומר", "כי", "אם", "צלי", "אש", "לומר", "לך", "בשעה", "שישנו", "בקום", "אכול", "צלי", "ישנו", "בבל", "תאכל", "נא", "בשעה", "שאינו", "בקום", "אכול", "צלי", "אינו", "בבל", "תאכל", "נא"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11

def allTimes (_night : Bool) := true
def reversed (night : Bool) := !night
def linked (night : Bool) := night

theorem competingInferences (n : Bool) :
    ((words.drop 2).take 8 = ["יכול", "אכל", "כזית", "נא", "מבעוד", "יום", "יהא", "חייב"] ∧
     (words.drop 44).take 9 = ["בשעה", "שישנו", "בקום", "אכול", "צלי", "אינו", "בבל", "תאכל", "נא"]) ∧
    (allTimes n ≠ reversed n ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem timeLink (n : Bool) :
    ((words.drop 55).take 5 = ["שהרי", "הותר", "מכללו", "אצל", "צלי"] ∧
     (words.drop 101).take 9 = ["בשעה", "שאינו", "בקום", "אכול", "צלי", "אינו", "בבל", "תאכל", "נא"]) ∧
    (linked n ≠ reversed n ∧ (linked n ≠ allTimes n ↔ n = false)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.HalfRoastedBeforeDark
