import VerifiedTalmud.Catalog
/-! 38b:13–14. Record the chain of attribution in the order stated. The tanna is introduced as disagreeing with Rabbi. The flags record a knot on every segment and the loosening of the upper knot. Without separate knots, loosening the top undoes everything. -/
namespace Talmud.NuriTransmissionChain
open Catalog

def paragraph13 : List String := ["ומאן", "תנא", "דפליג", "עליה", "דרבי", "האי", "תנא", "הוא", "דתניא", "רבי", "יצחק", "אומר", "משום", "ר'", "נתן", "שאמר", "משום", "רבי", "יוסי", "הגלילי", ".", "שאמר", "משום", "רבי", "יוחנן", "בן", "נורי", "אין", "לו", "תכלת", "מטיל", "לבן"]
def paragraph14 : List String := ["אמר", "רבא", "שמע", "מינה", "צריך", "לקשור", "על", "כל", "חוליא", "וחוליא", "דאי", "ס\"ד", "לא", "צריך", "הא", "דאמרי", "בני", "רבי", "חייא", "גרדומי", "תכלת", "כשרין", "וגרדומי", "אזוב", "כשרין", "כיון", "דאישתרי", "ליה", "עילאי", "אישתרי", "ליה", "כולה"]

def words : List String := paragraph13 ++ paragraph14
abbrev source (p : Person) : Option Person := if p = «rabbi-yitzhak» then some «rabbi-natan-habavli» else if p = «rabbi-natan-habavli» then some «rabbi-yose-hagelili» else if p = «rabbi-yose-hagelili» then some «rabbi-yohanan-b-nuri» else none
abbrev holds (knotEach upperUndone : Bool) := knotEach || !upperUndone

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 3 = ["דפליג", "עליה", "דרבי"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 9).take 2 = ["רבי", "יצחק"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 14).take 1 = ["נתן"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 18).take 2 = ["יוסי", "הגלילי"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 24).take 3 = ["יוחנן", "בן", "נורי"]) else
  if p = «rava» then decide ((words.drop 32).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 6 = ["רבי", "יצחק", "אומר", "משום", "ר'", "נתן"] ∧
     (words.drop 15).take 5 = ["שאמר", "משום", "רבי", "יוסי", "הגלילי"]) ∧
    (source «rabbi-yitzhak» = some «rabbi-natan-habavli» ∧ source «rabbi-natan-habavli» = some «rabbi-yose-hagelili» ∧ source «rabbi-yose-hagelili» = some «rabbi-yohanan-b-nuri» ∧ source «rabbi-yohanan-b-nuri» = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k u : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rava» = true ∧
     (words.drop 36).take 6 = ["צריך", "לקשור", "על", "כל", "חוליא", "וחוליא"] ∧
     (words.drop 57).take 7 = ["כיון", "דאישתרי", "ליה", "עילאי", "אישתרי", "ליה", "כולה"]) ∧
    (holds k u = false ↔ k = false ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases u <;> decide

end Talmud.NuriTransmissionChain
