import VerifiedTalmud.Catalog
/-! 27a:2. Contrast imposing a sukkah requirement from one egg onward with imposing none in the range under review. The two readings agree precisely below one egg. There is a reading on which the smaller portion calls for neither washing nor a sukkah, while at one egg washing is required and a sukkah is not. This witnesses the logical alternative, without adopting it as law. -/
namespace Talmud.YosefAndTheEggThresholdInference
open Catalog

def words : List String := ["וכשנתנו", "לו", "לרבי", "צדוק", "אוכל", "פחות", "מכביצה", "נטלו", "במפה", "ואכלו", "חוץ", "לסוכה", "ולא", "בירך", "אחריו", "הא", "כביצה", "בעי", "סוכה", "לימא", "תיהוי", "תיובתיה", "דרב", "יוסף", "ואביי", "דילמא", "פחות", "מכביצה", "נטילה", "וברכה", "לא", "בעי", "הא", "כביצה", "בעי", "נטילה", "וברכה:"]

def required (size egg : Nat) (threshold : Bool) := threshold && decide (egg ≤ size)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 23).take 1 = ["יוסף"]) else
  if p = «abaye» then decide ((words.drop 24).take 1 = ["ואביי"]) else
  false

theorem textualCase (n e : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 3 = ["אוכל", "פחות", "מכביצה"] ∧
     (words.drop 9).take 3 = ["ואכלו", "חוץ", "לסוכה"] ∧
     (words.drop 15).take 4 = ["הא", "כביצה", "בעי", "סוכה"]) ∧
    (required n e true = required n e false ↔ n < e) := by
  refine ⟨by decide, ?_⟩
  simp [required]

theorem consequence (n e : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 25).take 7 = ["דילמא", "פחות", "מכביצה", "נטילה", "וברכה", "לא", "בעי"] ∧
     (words.drop 32).take 5 = ["הא", "כביצה", "בעי", "נטילה", "וברכה:"]) ∧
    (n < e → required n e true = false ∧ required n e false = false ∧ required e e true = true ∧ required e e false = false) := by
  refine ⟨by decide, ?_⟩
  intro h; simp [required, Nat.not_le.mpr h]

end Talmud.YosefAndTheEggThresholdInference
