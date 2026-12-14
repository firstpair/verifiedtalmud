import VerifiedTalmud.Catalog
/-! 66b:8–9. The flag marks a lineage defect, the son of a divorcee or of a woman released by ḥalitza. A ritual bath and a blemish are established by one. Abaye reads the contrast as a defect in the thing itself against one that comes from others. The same cases fall on each side. -/
namespace Talmud.DefectByOneOrTwo
open Catalog

def paragraph8 : List String := ["ודכותיה", "גבי", "בן", "גרושה", "ובן", "חלוצה", "דשתיק", "וקתני", "מקוה", "פסולו", "ביחיד", "ובעל", "מום", "פסולו", "ביחיד", "ואל", "יוכיח", "בן", "גרושה", "ובן", "חלוצה", "שפסולו", "בשנים"]
def paragraph9 : List String := ["ואביי", "אמר", "לעולם", "דקא", "מכחיש", "ליה", "ודקאמרת", "אמאי", "מהימן", "דאמר", "ליה", "שלח", "אחוי", "והיינו", "דקתני", "מקוה", "פסולו", "בגופו", "ובעל", "מום", "פסולו", "בגופו", "ואל", "יוכיח", "בן", "גרושה", "ובן", "חלוצה", "שפסולו", "מאחרים"]

def words : List String := paragraph8 ++ paragraph9
abbrev witnessesNeeded (lineage : Bool) : Nat := if lineage then 2 else 1
abbrev inBody (lineage : Bool) := !lineage

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 23).take 2 = ["ואביי", "אמר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 7 = ["מקוה", "פסולו", "ביחיד", "ובעל", "מום", "פסולו", "ביחיד"] ∧
     (words.drop 21).take 2 = ["שפסולו", "בשנים"]) ∧
    (witnessesNeeded l = 2 ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 39).take 2 = ["פסולו", "בגופו"] ∧
     (words.drop 51).take 2 = ["שפסולו", "מאחרים"]) ∧
    (inBody l = true ↔ witnessesNeeded l = 1) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.DefectByOneOrTwo
