import VerifiedTalmud.Catalog
/-! 36a:2–4. Items 0 and 1 are the trumpet and the shofar, 2 and 3 the willow and the tzaftzafa, 4 and 5 the large and the small table. After the destruction each pair swapped names; there are three such pairs. The swap matters for buying and selling: a buyer who asks for one kind of table by the later name means the other. The same holds for the willow and the tzaftzafa, which matters for the lulav. -/
namespace Talmud.ThreeNamesSwappedAfterTheTemple
open Catalog

def paragraph2 : List String := ["ומאי", "שופר", "נמי", "חצוצרות", "כדרב", "חסדא", "דא\"ר", "חסדא", "הני", "תלת", "מילי", "אישתני", "שמייהו", "מכי", "חרב", "בית", "המקדש", "חצוצרתא", "שופרא", "שופרא", "חצוצרתא", "למאי", "נפקא", "מינה", "לשופר", "של", "ראש", "השנה"]
def paragraph3 : List String := ["ערבה", "צפצפה", "צפצפה", "ערבה", "למאי", "נ\"מ", "ללולב"]
def paragraph4 : List String := ["פתורה", "פתורתא", "פתורתא", "פתורה", "למאי", "נ\"מ", "למקח", "וממכר"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev nameOf (later : Bool) (item : Nat) : Nat := if later then (if item % 2 = 0 then item + 1 else item - 1) else item
abbrev swappedPairs : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 4).take 2 = ["כדרב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 8).take 9 = ["הני", "תלת", "מילי", "אישתני", "שמייהו", "מכי", "חרב", "בית", "המקדש"]) ∧
    (swappedPairs = 3 ∧ nameOf true 0 = 1 ∧ nameOf true 1 = 0 ∧ nameOf false 0 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 35).take 8 = ["פתורה", "פתורתא", "פתורתא", "פתורה", "למאי", "נ\"מ", "למקח", "וממכר"]) ∧
    (nameOf true 4 = 5 ∧ nameOf true 5 = 4 ∧ nameOf true 2 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeNamesSwappedAfterTheTemple
