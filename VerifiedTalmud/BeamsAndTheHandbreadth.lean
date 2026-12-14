import VerifiedTalmud.Catalog
/-! 22a:7–9. The inference drawn from the teaching about beams. Rav Kahana, who repeats it, is not linked because several sages bear the name. Rav Ashi objects from a teaching that measures the gap in handbreadths. -/
namespace Talmud.BeamsAndTheHandbreadth
open Catalog

def paragraph7 : List String := ["ותני", "עלה", "בד\"א", "בזמן", "שיש", "בהן", "טפח", "וביניהן", "פותח", "טפח", "אבל", "אין", "ביניהן", "פותח", "טפח", "טומאה", "תחת", "אחת", "מהן", "תחתיה", "טמא", "ביניהן", "ועל", "גביהן", "טהור", "אלמא", "כי", "אית", "ביה", "טפח", "אמרינן", "חבוט", "רמי", "וכי", "לית", "ביה", "טפח", "לא", "אמרינן", "חבוט", "רמי", "שמע", "מינה"]
def paragraph8 : List String := ["יתיב", "רב", "כהנא", "וקאמר", "להא", "שמעתא", "אמר", "ליה", "רב", "אשי", "לרב", "כהנא", "וכל", "היכא", "דלית", "ביה", "טפח", "לא", "אמרינן", "חבוט", "רמי"]
def paragraph9 : List String := ["והא", "תניא", "קורה", "היוצאה", "מכותל", "זה", "ואינה", "נוגעת", "בכותל", "זה", "וכן", "שתי", "קורות", "אחת", "יוצאה", "מכותל", "זה", "ואחת", "יוצאה", "מכותל", "זה", "ואינן", "נוגעות", "זו", "בזו", "פחות", "משלשה", "אינו", "צריך", "להביא", "קורה", "אחרת", "שלשה", "צריך", "להביא", "קורה", "אחרת"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev lowered (handbreadthWide gapOfHandbreadth : Bool) := handbreadthWide && gapOfHandbreadth
abbrev needsBeam (gap : Nat) : Bool := decide (gap ≥ 3)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 51).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 33).take 8 = ["וכי", "לית", "ביה", "טפח", "לא", "אמרינן", "חבוט", "רמי"]) ∧
    (lowered h true = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 89).take 7 = ["פחות", "משלשה", "אינו", "צריך", "להביא", "קורה", "אחרת"]) ∧
    (needsBeam 2 = false ∧ needsBeam 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeamsAndTheHandbreadth
