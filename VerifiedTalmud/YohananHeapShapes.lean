import VerifiedTalmud.Catalog
/-! 91a:6–7. Assume the other prerequisites and no independent evidence of impurity. The flag records a discovery beneath the heap. Compare only the two shapes in the supporting teaching. -/
namespace Talmud.YohananHeapShapes
open Catalog

def paragraph6 : List String := ["לפיכך", "אם", "אירע", "וכו':", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "ר'", "יוחנן", "לא", "שנו", "אלא", "גל", "עגול", "אבל", "גל", "ארוך", "פטור", "מלעשות", "פסח", "שני", "אימא", "טהור", "היה", "בשעת", "שחיטה"]
def paragraph7 : List String := ["תניא", "נמי", "הכי", "ר\"ש", "בנו", "של", "רבי", "יוחנן", "בן", "ברוקה", "אומר", "מפקח", "בגל", "עתים", "פטור", "עתים", "חייב", "כיצד", "גל", "עגול", "ונמצאת", "טומאה", "תחתיו", "חייב", "גל", "ארוך", "ונמצאת", "טומאה", "תחתיו", "פטור", "אימא", "טהור", "היה", "בשעת", "שחיטה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev repeatOffering (roundHeap found : Bool) := roundHeap = true ∧ found = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 1 = ["יוחנן"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 5).take 1 = ["רבה"]) else
  false

theorem textualCase (found : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 15).take 2 = ["גל", "עגול"] ∧
     (words.drop 17).take 4 = ["אבל", "גל", "ארוך", "פטור"] ∧
     (words.drop 24).take 5 = ["אימא", "טהור", "היה", "בשעת", "שחיטה"]) ∧
    ((repeatOffering true found ∧ ¬ repeatOffering false found) ↔ found = true) := by
  refine ⟨by decide, ?_⟩
  cases found <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 47).take 6 = ["גל", "עגול", "ונמצאת", "טומאה", "תחתיו", "חייב"] ∧
     (words.drop 53).take 6 = ["גל", "ארוך", "ונמצאת", "טומאה", "תחתיו", "פטור"]) ∧
    (¬ repeatOffering r true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.YohananHeapShapes
