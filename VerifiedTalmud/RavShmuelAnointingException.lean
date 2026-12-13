import VerifiedTalmud.Catalog
/-! 76a:6–7. Hold the upper substance cold and limit the comparison to the proposed deep absorption. The scant amount is the exception supplied at the end. In the described hot lower case the absence of deep penetration under both readings is equivalent to applying the scant-amount exception in this model. -/
namespace Talmud.RavShmuelAnointingException
open Catalog

def paragraph6 : List String := ["תנן", "סכו", "בשמן", "של", "תרומה", "אם", "חבורת", "כהנים", "יאכלו", "אם", "של", "ישראל", "אם", "חי", "הוא", "ידיחנו", "אם", "צלי", "הוא", "יקלוף", "את", "החיצון", "בשלמא", "לרב", "דאמר", "עילאה", "גבר", "אמטו", "להכי", "סגי", "ליה", "בקליפה", "משום", "דעילאה", "צונן", "הוא"]
def paragraph7 : List String := ["אלא", "לשמואל", "דאמר", "תתאה", "גבר", "כיון", "דחם", "הוא", "מבלע", "בלע", "אמאי", "סגי", "ליה", "בקליפה", "ניתסר", "לגמרי", "שאני", "סיכה", "דמשהו", "בעלמא", "הוא", "דעבידא"]

def words : List String := paragraph6 ++ paragraph7
abbrev penetrates (lower hotBelow scant : Bool) := lower = true ∧ hotBelow = true ∧ scant = false

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 23).take 1 = ["לרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 37).take 1 = ["לשמואל"]) else
  false

theorem textualCase (h s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 25).take 2 = ["עילאה", "גבר"] ∧
     (words.drop 39).take 2 = ["תתאה", "גבר"] ∧
     (words.drop 52).take 6 = ["שאני", "סיכה", "דמשהו", "בעלמא", "הוא", "דעבידא"]) ∧
    ((penetrates true h s ∧ ¬ penetrates false h s) ↔ h = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 6 = ["אם", "צלי", "הוא", "יקלוף", "את", "החיצון"] ∧
     (words.drop 46).take 4 = ["אמאי", "סגי", "ליה", "בקליפה"] ∧
     (words.drop 52).take 2 = ["שאני", "סיכה"]) ∧
    ((∀ lower : Bool, ¬ penetrates lower true s) ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavShmuelAnointingException
