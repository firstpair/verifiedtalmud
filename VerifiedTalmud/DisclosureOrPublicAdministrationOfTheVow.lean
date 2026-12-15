import VerifiedTalmud.Catalog
/-! 45b:16–19. Assume the sage would refuse dissolution upon hearing the circumstances. Track only the concern about dissolution after the vow. Isolate the second proposal. The final fragment begins a further reply without completing it. -/
namespace Talmud.DisclosureOrPublicAdministrationOfTheVow
open Catalog

def paragraph16 : List String := ["והנושא", "נשים", "כו':", "תנא", "נודר", "ועובד", "יורד", "ומגרש"]
def paragraph17 : List String := ["וליחוש", "דלמא", "אזיל", "לגבי", "חכם", "ושרי", "ליה", "קסבר", "צריך", "לפרט", "את", "הנדר"]
def paragraph18 : List String := ["הניחא", "למ\"ד", "צריך", "לפרט", "את", "הנדר", "אלא", "למ\"ד", "אין", "צריך", "לפרט", "את", "הנדר", "מאי", "איכא", "למימר", "דמדרינן", "ליה", "ברבים"]
def paragraph19 : List String := ["הניחא", "למ\"ד", "נדר", "שהודר", "ברבים", "אין", "לו", "הפרה", "אלא", "למ\"ד", "יש", "לו", "הפרה", "מאי", "איכא", "למימר", "דמדרינן"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev effectiveBarrier (disclose publicVow irrevocable : Bool) := disclose || (publicVow && irrevocable)

theorem textualCase (p i : Bool) :
    ((words.drop 3).take 5 = ["תנא", "נודר", "ועובד", "יורד", "ומגרש"] ∧
     (words.drop 15).take 5 = ["קסבר", "צריך", "לפרט", "את", "הנדר"]) ∧
    (effectiveBarrier true p i = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

theorem consequence (p i : Bool) :
    ((words.drop 36).take 3 = ["דמדרינן", "ליה", "ברבים"] ∧
     (words.drop 41).take 6 = ["נדר", "שהודר", "ברבים", "אין", "לו", "הפרה"]) ∧
    (effectiveBarrier false p i = true ↔ p = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

end Talmud.DisclosureOrPublicAdministrationOfTheVow
