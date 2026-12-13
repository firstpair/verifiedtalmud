import VerifiedTalmud.Catalog
/-! 29b:16. Whether a dispute over mixed intentions exists, independent of its resolution. -/
namespace Talmud.IntentionRites
open Catalog

def words : List String := ["גמ׳", "אמר", "אילפא", "מחלוקת", "בשתי", "עבודות", "אבל", "בעבודה", "אחת", "דברי", "הכל", "עירוב", "מחשבות", "הוי", "ורבי", "יוחנן", "אמר", "אף", "בעבודה", "אחת", "מחלוקת"]

def named (p : Person) : Bool :=
  if p = «ilfa» then decide ((words.drop 2).take 1 = ["אילפא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 2 = ["ורבי", "יוחנן"]) else
  false
def disputed (p : Person) (twoRites : Bool) := p = «rabbi-yochanan-b-napacha» || (p = «ilfa» && twoRites)

theorem difference (t : Bool) :
    named «ilfa» = true ∧
    named «rabbi-yochanan-b-napacha» = true ∧
    (words.drop 3).take 3 = ["מחלוקת", "בשתי", "עבודות"] ∧
    (words.drop 17).take 4 = ["אף", "בעבודה", "אחת", "מחלוקת"] ∧
    (disputed «ilfa» t ≠ disputed «rabbi-yochanan-b-napacha» t ↔ t = false) := by
  cases t <;> decide

theorem overlap (t : Bool) :
    named «ilfa» = true ∧
    named «rabbi-yochanan-b-napacha» = true ∧
    (words.drop 6).take 8 = ["אבל", "בעבודה", "אחת", "דברי", "הכל", "עירוב", "מחשבות", "הוי"] ∧
    (disputed «ilfa» t = true → disputed «rabbi-yochanan-b-napacha» t = true) := by
  cases t <;> decide

end Talmud.IntentionRites
