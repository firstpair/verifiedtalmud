import VerifiedTalmud.Catalog
/-! 12b:8–9. The first flag marks a living animal, the second the view of Rabbi Yose HaGelili. A priest’s portion is received after slaughter, so on any view it betroths no one. Rabbi Yose HaGelili holds offerings of lesser sanctity to be their owner’s property only while alive; after slaughter the priests receive them from the table of the Most High. -/
namespace Talmud.PortionAfterSlaughterBetrothsNoOne
open Catalog

def paragraph8 : List String := ["והתנן", "המקדש", "בחלקו", "בין", "בקדשי", "קדשים", "בין", "בקדשים", "קלים", "אינה", "מקודשת", "לימא", "דלא", "כרבי", "יוסי", "הגלילי"]
def paragraph9 : List String := ["אפי'", "תימא", "ר'", "יוסי", "הגלילי", "כי", "אמר", "ר'", "יוסי", "הגלילי", "מחיים", "אבל", "לאחר", "שחיטה", "אפילו", "רבי", "יוסי", "הגלילי", "מודה", "דכי", "קא", "זכו", "משלחן", "גבוה", "קא", "זכו"]

def words : List String := paragraph8 ++ paragraph9
abbrev ownersProperty (alive yoseHaGelili : Bool) := alive && yoseHaGelili
abbrev betrothalTakes (alive yoseHaGelili : Bool) := ownersProperty alive yoseHaGelili

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 31).take 4 = ["רבי", "יוסי", "הגלילי", "מודה"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 3).take 8 = ["בין", "בקדשי", "קדשים", "בין", "בקדשים", "קלים", "אינה", "מקודשת"]) ∧
    (betrothalTakes false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 27).take 8 = ["אבל", "לאחר", "שחיטה", "אפילו", "רבי", "יוסי", "הגלילי", "מודה"]) ∧
    (ownersProperty true true = true ∧ ownersProperty false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PortionAfterSlaughterBetrothsNoOne
