import VerifiedTalmud.Catalog
/-! 89a:18–19. Track registration and withdrawal before slaughter. A later announcement cannot first enroll someone after that point. Assume both groups were registered in advance. Under that assumption only a difference in withdrawals changes their status. The narrative distinguishes eagerness. -/
namespace Talmud.RegistrationBeforeTheChildrensRace
open Catalog

def paragraph18 : List String := ["דיקא", "נמי", "דקתני", "ומזכה", "אחיו", "עמו", "אי", "אמרת", "בשלמא", "דאמנינהו", "מעיקרא", "שפיר", "אלא", "אי", "אמרת", "דלא", "אמנינהו", "מעיקרא", "לבתר", "דשחיט", "מי", "קא", "מתמנו", "והא", "תנן", "נמנין", "ומושכין", "ידיהן", "ממנו", "עד", "שישחט", "ש\"מ"]
def paragraph19 : List String := ["תניא", "נמי", "הכי", "מעשה", "וקדמו", "בנות", "לבנים", "ונמצא", "בנות", "זריזות", "ובנים", "שפלים:"]

def words : List String := paragraph18 ++ paragraph19
abbrev enrolled108 (prior withdrew : Bool) := prior && !withdrew

theorem textualCase (p w : Bool) :
    ((words.drop 9).take 3 = ["דאמנינהו", "מעיקרא", "שפיר"] ∧
     (words.drop 18).take 5 = ["לבתר", "דשחיט", "מי", "קא", "מתמנו"] ∧
     (words.drop 25).take 6 = ["נמנין", "ומושכין", "ידיהן", "ממנו", "עד", "שישחט"]) ∧
    (enrolled108 p w = true ↔ p = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

theorem consequence (d s : Bool) :
    ((words.drop 3).take 3 = ["ומזכה", "אחיו", "עמו"] ∧
     (words.drop 35).take 9 = ["מעשה", "וקדמו", "בנות", "לבנים", "ונמצא", "בנות", "זריזות", "ובנים", "שפלים:"]) ∧
    (enrolled108 true d ≠ enrolled108 true s ↔ d ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

end Talmud.RegistrationBeforeTheChildrensRace
