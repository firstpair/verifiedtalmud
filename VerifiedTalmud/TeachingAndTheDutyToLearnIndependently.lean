import VerifiedTalmud.Catalog
/-! 29b:8–10. Distinguish whether teaching is required from whether it actually occurred. Compose the two stated rules on obligation. This describes the passage’s argument and makes no claim about ability or permission. -/
namespace Talmud.TeachingAndTheDutyToLearnIndependently
open Catalog

def paragraph8 : List String := ["ללמדו", "תורה:", "מנלן", "דכתיב", "(דברים", "יא,", "יט)", "ולמדתם", "אותם", "את", "בניכם", "והיכא", "דלא", "אגמריה", "אבוה", "מיחייב", "איהו", "למיגמר", "נפשיה", "דכתיב", "ולמדתם"]
def paragraph9 : List String := ["איהי", "מנלן", "דלא", "מיחייבא", "דכתיב", "ולימדתם", "ולמדתם", "כל", "שמצווה", "ללמוד", "מצווה", "ללמד", "וכל", "שאינו", "מצווה", "ללמוד", "אינו", "מצווה", "ללמד"]
def paragraph10 : List String := ["ואיהי", "מנלן", "דלא", "מיחייבה", "למילף", "נפשה", "דכתיב", "ולימדתם", "ולמדתם", "כל", "שאחרים", "מצווין", "ללמדו", "מצווה", "ללמד", "את", "עצמו", "וכל", "שאין", "אחרים", "מצווין", "ללמדו", "אין", "מצווה", "ללמד", "את", "עצמו", "ומנין", "שאין", "אחרים", "מצווין", "ללמדה", "דאמר", "קרא", "ולמדתם", "אותם", "את", "בניכם", "ולא", "בנותיכם"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev self59 (othersMustTeach : Bool) := othersMustTeach
abbrev teach59 (mustLearn : Bool) := mustLearn
abbrev fallback59 (duty taught : Bool) := duty && !taught

theorem textualCase (d t : Bool) :
    ((words.drop 11).take 8 = ["והיכא", "דלא", "אגמריה", "אבוה", "מיחייב", "איהו", "למיגמר", "נפשיה"]) ∧
    (fallback59 (self59 d) t = true ↔ d = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases t <;> decide

theorem consequence (d : Bool) :
    ((words.drop 28).take 5 = ["כל", "שמצווה", "ללמוד", "מצווה", "ללמד"] ∧
     (words.drop 49).take 8 = ["כל", "שאחרים", "מצווין", "ללמדו", "מצווה", "ללמד", "את", "עצמו"] ∧
     (words.drop 74).take 6 = ["ולמדתם", "אותם", "את", "בניכם", "ולא", "בנותיכם"]) ∧
    (teach59 (self59 d) = d ∧ teach59 (self59 (!d)) ≠ teach59 (self59 d)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TeachingAndTheDutyToLearnIndependently
