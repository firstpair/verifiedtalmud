import VerifiedTalmud.Catalog
/-! 25b:2. The flags mark that the man is a Jew and that his wife is with him. The Gemara assumes a gentile’s wife does not guard him. Same flags. A Jew’s wife who is with him guards him. -/
namespace Talmud.WifeAsGuardAgainstSin
open Catalog

def words : List String := ["לא", "צריכא", "באשתו", "עמו", "עובד", "כוכבים", "אין", "אשתו", "משמרתו", "אבל", "ישראל", "אשתו", "משמרתו"]

abbrev wifeGuards (jew wifePresent : Bool) : Bool := jew && wifePresent

theorem textualCase (w : Bool) :
    ((words.drop 4).take 5 = ["עובד", "כוכבים", "אין", "אשתו", "משמרתו"]) ∧
    (wifeGuards false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    ((words.drop 9).take 4 = ["אבל", "ישראל", "אשתו", "משמרתו"]) ∧
    (wifeGuards true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WifeAsGuardAgainstSin
