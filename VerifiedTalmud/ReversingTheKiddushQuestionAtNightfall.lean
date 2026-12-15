import VerifiedTalmud.Catalog
/-! 106a:5–7. Each list records the starting case followed by the case needing a derivation. Compare only the two periods mentioned, without equating the respective recitations. -/
namespace Talmud.ReversingTheKiddushQuestionAtNightfall
open Catalog

def paragraph5 : List String := ["ת\"ר", "(שמות", "כ,", "ז)", "זכור", "את", "יום", "השבת", "לקדשו", "זוכרהו", "על", "היין", "אין", "לי", "אלא", "ביום", "בלילה", "מנין", "ת\"ל", "זכור", "את", "יום", "השבת", "לקדשו"]
def paragraph6 : List String := ["בלילה", "מנין", "אדרבה", "עיקר", "קדושא", "בלילה", "הוא", "קדיש", "דכי", "קדיש", "תחלת", "יומא", "בעי", "לקידושי", "ותו", "בלילה", "מנין", "ת\"ל", "זכור", "את", "יום", "תנא", "מיהדר", "אלילה", "וקא", "נסיב", "ליה", "קרא", "דיממא"]
def paragraph7 : List String := ["ה\"ק", "זכור", "את", "יום", "השבת", "לקדשו", "זוכרהו", "על", "היין", "בכניסתו", "אין", "לי", "אלא", "בלילה", "ביום", "מנין", "ת\"ל", "זכור", "את", "יום", "השבת"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
inductive Time where | night | day deriving DecidableEq
abbrev original := [Time.day,.night]
abbrev corrected := [Time.night,.day]

theorem textualCase  :
    ((words.drop 12).take 6 = ["אין", "לי", "אלא", "ביום", "בלילה", "מנין"] ∧
     (words.drop 27).take 4 = ["עיקר", "קדושא", "בלילה", "הוא"] ∧
     (words.drop 63).take 6 = ["אין", "לי", "אלא", "בלילה", "ביום", "מנין"]) ∧
    (corrected = original.reverse ∧ corrected.head? = some .night ∧ corrected.getLast? = some .day) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Time) :
    ((words.drop 59).take 4 = ["זוכרהו", "על", "היין", "בכניסתו"] ∧
     (words.drop 67).take 7 = ["ביום", "מנין", "ת\"ל", "זכור", "את", "יום", "השבת"]) ∧
    (t ∈ original ↔ t ∈ corrected) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ReversingTheKiddushQuestionAtNightfall
