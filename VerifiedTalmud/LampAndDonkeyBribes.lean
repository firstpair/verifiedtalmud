import VerifiedTalmud.Catalog
/-! 116b:1–2. The flags stand for the two rulings quoted, equal inheritance and no inheritance for a daughter beside a son. He gave one on each day, never both. Give each bribe a value. The model supposes that the greater bribe decided the case, which is the point of the satire. -/
namespace Talmud.LampAndDonkeyBribes
open Catalog

def paragraph1 : List String := ["דהוה", "שקיל", "שמא", "דלא", "מקבל", "שוחדא", "בעו", "לאחוכי", "ביה", "אעיילא", "ליה", "שרגא", "דדהבא", "ואזול", "לקמיה", "אמרה", "ליה", "בעינא", "דניפלגי", "לי", "בנכסי", "דבי", "נשי", "אמר", "להו", "פלוגו", "א\"ל", "כתיב", "לן", "במקום", "ברא", "ברתא", "לא", "תירות", "א\"ל", "מן", "יומא", "דגליתון", "מארעכון", "איתנטלית", "אורייתא", "דמשה", "ואיתיהיבת", "ספרא", "אחריתי", "וכתיב", "ביה", "ברא", "וברתא", "כחדא", "ירתון"]
def paragraph2 : List String := ["למחר", "הדר", "עייל", "ליה", "איהו", "חמרא", "לובא", "אמר", "להו", "שפילית", "לסיפיה", "דספרא", "וכתב", "ביה", "אנא", "לא", "למיפחת", "מן", "אורייתא", "דמשה", "אתיתי", "[ולא]", "לאוספי", "על", "אורייתא", "דמשה", "אתיתי", "וכתיב", "ביה", "במקום", "ברא", "ברתא", "לא", "תירות", "אמרה", "ליה", "נהור", "נהוריך", "כשרגא", "א\"ל", "רבן", "גמליאל", "אתא", "חמרא", "ובטש", "לשרגא:"]

def words : List String := paragraph1 ++ paragraph2
def wins (lamp donkey : Nat) := donkey < lamp

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 91).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 47).take 4 = ["ברא", "וברתא", "כחדא", "ירתון"]) ∧
    (a ≠ b ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (l d : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 93).take 4 = ["אתא", "חמרא", "ובטש", "לשרגא:"]) ∧
    (l ≤ d → ¬ wins l d) := by
  refine ⟨by decide, ?_⟩
  unfold wins
  omega

end Talmud.LampAndDonkeyBribes
