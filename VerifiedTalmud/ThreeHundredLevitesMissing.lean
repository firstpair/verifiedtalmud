import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5a:8. Twenty-two thousand and three hundred, read off the Hebrew numerals. The collective figure, 22,000, is taken from Numbers 3:39 as the English gives it. This edition’s Hebrew repeats 22,300 for the collective count, which leaves the question without content; the question “where did they go” requires the lower total. -/
namespace Talmud.ThreeHundredLevitesMissing
open Catalog

def words : List String := ["שאל", "קונטרוקוס", "השר", "את", "רבן", "יוחנן", "בן", "זכאי", "בפרטן", "של", "לוים", "אתה", "מוצא", "עשרים", "ושנים", "אלף", "ושלש", "מאות", "בכללן", "אתה", "מוצא", "עשרים", "ושנים", "אלף", "ושלש", "מאות", "להיכן", "הלכו"]

abbrev missing (individual collective : Nat) : Nat := individual - collective

def inPassage (p : Person) : Bool :=
  if p = «kontrokos-the-officer» then decide ((words.drop 1).take 2 = ["קונטרוקוס", "השר"]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 4).take 4 = ["רבן", "יוחנן", "בן", "זכאי"]) else
  false

theorem textualCase (t h : Nat) :
    (inPassage «kontrokos-the-officer» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 8).take 10 = ["בפרטן", "של", "לוים", "אתה", "מוצא", "עשרים", "ושנים", "אלף", "ושלש", "מאות"]) ∧
    (t = 22 → h = 3 → t * 1000 + h * 100 = 22300) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Nat) :
    (inPassage «kontrokos-the-officer» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 26).take 2 = ["להיכן", "הלכו"]) ∧
    (c = 22000 → missing 22300 c = 300) := by
  refine ⟨by decide, ?_⟩
  unfold missing
  omega

end Talmud.ThreeHundredLevitesMissing
