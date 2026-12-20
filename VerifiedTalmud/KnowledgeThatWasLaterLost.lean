import VerifiedTalmud.Catalog
import VerifiedTalmud.ThreeWaysOfCountingMistakes
/-! 68a:9. Use the construction of Rav and Shmuel at this stage. Contrast two people now unaware and assume at least two Sabbaths, with qualifying acts on each. Compare the former knower with one who knows the rule but misidentifies the days. Both use the same day count in this answer. -/
namespace Talmud.KnowledgeThatWasLaterLost
open Catalog

def words : List String := ["אבל", "הכיר", "ולבסוף", "שכח", "מאי", "חייב", "על", "כל", "שבת", "ושבת", "אדתני", "היודע", "עיקר", "שבת", "ועשה", "מלאכות", "הרבה", "בשבתות", "הרבה", "חייב", "על", "כל", "שבת", "ושבת", "ליתני", "הכיר", "ולבסוף", "שכח", "וכ\"ש", "הא", "מאי", "היודע", "עיקר", "שבת", "מי", "שהיה", "יודע", "עיקרה", "של", "שבת", "ושכחה"]
def context68ap8 : List String := ["רב", "ושמואל", "דאמרי", "תרוייהו", "מתניתין", "בתינוק", "שנשבה", "לבין", "הנכרים", "וגר", "שנתגייר", "לבין", "הנכרים", "אבל", "הכיר", "ולבסוף", "שכח", "חייב", "על", "כל", "שבת", "ושבת", "תנן", "השוכח", "עיקר", "שבת", "לאו", "מכלל", "דהויא", "ליה", "ידיעה", "מעיקרא", "לא", "מאי", "כל", "השוכח", "עיקר", "שבת", "דהיתה", "שכוח", "ממנו", "עיקרה", "של", "שבת"]


open ThreeWaysOfCountingMistakes
def history (before now : Bool) (d : Nat) := offerings (before || now) false d 1

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context68ap8.drop 0).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((context68ap8.drop 1).take 1 = ["ושמואל"]) else
  false

theorem readingThePresent (old now : Bool) (d : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context68ap8.drop 5).take 8 = ["בתינוק", "שנשבה", "לבין", "הנכרים", "וגר", "שנתגייר", "לבין", "הנכרים"] ∧
     (words.drop 0).take 10 = ["אבל", "הכיר", "ולבסוף", "שכח", "מאי", "חייב", "על", "כל", "שבת", "ושבת"]) ∧
    (2 ≤ d → (history old now d ≠ offerings now false d 1 ↔ old = true ∧ now = false)) := by
  refine ⟨by decide, ?_⟩
  cases old <;> cases now <;> simp [history, offerings] <;> omega

theorem priorSuffices (d : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 34).take 7 = ["מי", "שהיה", "יודע", "עיקרה", "של", "שבת", "ושכחה"]) ∧
    (history true false d = history true true d ∧ history true false d = d) := by
  refine ⟨by decide, ?_⟩
  simp [history, offerings]

end Talmud.KnowledgeThatWasLaterLost
