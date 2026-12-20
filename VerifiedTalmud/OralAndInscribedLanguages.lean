import VerifiedTalmud.Catalog
/-! 32a:6, 32a:13. The blessings and curses belong to the restricted list. Compare any understood language with Hebrew alone, fixing comprehension and all other conditions. Treat the spoken and written requirements separately. Assume the written set contains Hebrew once. The other language versions number sixty-nine regardless of a single oral language. -/
namespace Talmud.OralAndInscribedLanguages
open Catalog

def paragraph6 : List String := ["ואלו", "נאמרין", "בלשון", "הקודש", "מקרא", "ביכורים", "וחליצה", "ברכות", "וקללות", "ברכת", "כהנים", "וברכת", "כהן", "גדול", "ופרשת", "המלך", "ופרשת", "עגלה", "ערופה", "ומשוח", "מלחמה", "בשעה", "שמדבר", "אל", "העם"]
def paragraph13 : List String := ["ואחר", "כך", "הביאו", "את", "האבנים", "ובנו", "את", "המזבח", "וסדוהו", "בסיד", "וכתבו", "עליו", "את", "כל", "דברי", "התורה", "בשבעים", "לשון", "שנאמר", "(דברים", "כז,", "ח)", "באר", "היטב", "ונטלו", "את", "האבנים", "ובאו"]
def context32ap5 : List String := ["מתני׳", "אלו", "נאמרין", "בכל", "לשון", "פרשת", "סוטה", "ווידוי", "מעשר", "קרית", "שמע", "ותפלה", "וברכת", "המזון", "ושבועת", "העדות", "ושבועת", "הפיקדון"]
def context32ap12 : List String := ["הפכו", "פניהם", "כלפי", "הר", "גריזים", "ופתחו", "בברכה", "ברוך", "האיש", "אשר", "לא", "יעשה", "פסל", "ומסכה", "ואלו", "ואלו", "עונין", "אמן", "הפכו", "פניהם", "כלפי", "הר", "עיבל", "ופתחו", "בקללה", "(דברים", "כז,", "טו)", "ארור", "האיש", "אשר", "יעשה", "פסל", "ומסכה", "ואלו", "ואלו", "עונין", "אמן", "עד", "שגומרין", "ברכות", "וקללות"]
def context32bp1 : List String := ["ולנו", "במקומן"]
def words : List String := paragraph6 ++ paragraph13

def usable (fixed hebrew : Bool) := !fixed || hebrew

theorem speech (h : Bool) :
    ((context32ap5.drop 1).take 4 = ["אלו", "נאמרין", "בכל", "לשון"] ∧
     (context32ap12.drop 5).take 2 = ["ופתחו", "בברכה"] ∧
     (context32ap12.drop 23).take 2 = ["ופתחו", "בקללה"] ∧
     (words.drop 0).take 9 = ["ואלו", "נאמרין", "בלשון", "הקודש", "מקרא", "ביכורים", "וחליצה", "ברכות", "וקללות"]) ∧
    (usable true h ≠ usable false h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem inscription (other : Nat) :
    ((context32ap12.drop 5).take 2 = ["ופתחו", "בברכה"] ∧
     (context32ap12.drop 23).take 2 = ["ופתחו", "בקללה"] ∧
     (context32bp1.drop 0).take 2 = ["ולנו", "במקומן"] ∧
     (words.drop 35).take 8 = ["וכתבו", "עליו", "את", "כל", "דברי", "התורה", "בשבעים", "לשון"] ∧
     (words.drop 49).take 4 = ["ונטלו", "את", "האבנים", "ובאו"]) ∧
    (1 + other = 70 → other = 69 ∧ 0 < other) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OralAndInscribedLanguages
