import VerifiedTalmud.Catalog
/-! 123b:16–17. Measure the flayed hide and the amount needed for a grip in the same units. A true flag marks the hide on the neck. Other hide is left connected in this model. -/
namespace Talmud.HideGripAndNeck
open Catalog

def paragraph16 : List String := ["מתיב", "ר'", "ירמיה", "המפשיט", "בבהמה", "ובחיה", "בטהורה", "ובטמאה", "בדקה", "ובגסה", "לשטיח", "כדי", "אחיזה", "הא", "יתר", "מכדי", "אחיזה", "טהור", "ואמאי", "לימא", "חלים", "תרגמה", "ר'", "אבין", "ראשון", "ראשון", "עושה", "ניפול"]
def paragraph17 : List String := ["מתיב", "רב", "יוסף", "עור", "שעל", "הצואר", "רבי", "יוחנן", "בן", "נורי", "אומר", "אינו", "חבור", "אמאי", "הא", "חלים", "וקאי"]

def words : List String := paragraph16 ++ paragraph17
abbrev connected (neck : Bool) := !neck

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 2).take 1 = ["ירמיה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 30).take 1 = ["יוסף"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 35).take 3 = ["יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (f g : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 10).take 8 = ["לשטיח", "כדי", "אחיזה", "הא", "יתר", "מכדי", "אחיזה", "טהור"]) ∧
    (f ≤ g ∨ g < f) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 31).take 10 = ["עור", "שעל", "הצואר", "רבי", "יוחנן", "בן", "נורי", "אומר", "אינו", "חבור"]) ∧
    (connected n = false ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.HideGripAndNeck
