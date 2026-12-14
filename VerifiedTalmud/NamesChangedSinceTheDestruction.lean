import VerifiedTalmud.Catalog
/-! 34a:9–12. The flags mark Rav Ḥisda’s list (willow and ḥalfata, trumpet and shofar, the two tables) and Abaye’s addition. Abaye adds the two stomach compartments, bringing the swapped names to four. -/
namespace Talmud.NamesChangedSinceTheDestruction
open Catalog

def paragraph9 : List String := ["אמר", "רב", "חסדא", "הני", "תלת", "מילי", "אשתני", "שמייהו", "מכי", "חרב", "בית", "המקדש", "חלפת'", "ערבתא", "ערבתא", "חלפתא", "מאי", "נ\"מ", "ללולב"]
def paragraph10 : List String := ["שיפורא", "חצוצרתא", "חצוצרתא", "שיפורא", "מאי", "נפקא", "מינה", "לשופר", "של", "ראש", "השנה"]
def paragraph11 : List String := ["פתורתא", "פתורא", "פתורא", "פתורתא", "למאי", "נפקא", "מינה", "למקח", "וממכר"]
def paragraph12 : List String := ["אמר", "אביי", "אף", "אני", "אומר", "בי", "כסי", "הובלילא", "הובלילא", "בי", "כסי"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev renamed (hisdaList abayeAddition : Bool) : Nat := (if hisdaList then 3 else 0) + (if abayeAddition then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «abaye» then decide ((words.drop 40).take 1 = ["אביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 5 = ["הני", "תלת", "מילי", "אשתני", "שמייהו"]) ∧
    (renamed true a = 3 + (if a then 1 else 0)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 41).take 6 = ["אף", "אני", "אומר", "בי", "כסי", "הובלילא"]) ∧
    (renamed true true = 4 ∧ renamed false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NamesChangedSinceTheDestruction
