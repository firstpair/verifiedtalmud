import VerifiedTalmud.Catalog
/-! 114a:1. Use garment-set identifiers and hold all other conditions fixed. Test only the prohibition on wearing the cooking clothes to serve the cup. -/
namespace Talmud.ClothingForCookingAndServingWine
open Catalog

def words : List String := ["מניין", "לשנוי", "בגדים", "מן", "התורה", "שנא'", "(ויקרא", "ו,", "ד)", "ופשט", "את", "בגדיו", "ולבש", "בגדים", "אחרים", "ותנא", "דבי", "רבי", "ישמעאל", "לימדך", "תורה", "דרך", "ארץ", "בגדים", "שבישל", "בהן", "קדירה", "לרבו", "אל", "ימזוג", "בהן", "כוס", "לרבו"]

abbrev change (old newGarment : Nat) := decide (old ≠ newGarment)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 17).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (g : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 9).take 6 = ["ופשט", "את", "בגדיו", "ולבש", "בגדים", "אחרים"]) ∧
    (change g g = false) := by
  refine ⟨by decide, ?_⟩
  simp [change]

theorem consequence (cooking serving : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 16).take 3 = ["דבי", "רבי", "ישמעאל"] ∧
     (words.drop 23).take 10 = ["בגדים", "שבישל", "בהן", "קדירה", "לרבו", "אל", "ימזוג", "בהן", "כוס", "לרבו"]) ∧
    (change cooking serving = true ↔ serving ≠ cooking) := by
  refine ⟨by decide, ?_⟩
  simp [change, ne_comm]

end Talmud.ClothingForCookingAndServingWine
