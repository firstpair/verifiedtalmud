import VerifiedTalmud.Catalog
/-! 38a:5. The aligned explanation refers to Rav Yosef’s rule at 38a:4. In this comparison use the status of the dominant ingredient to classify the dish. Hold the fish exempt and the flour restricted. The answer treats the flour as decisive. -/
namespace Talmud.WhichIngredientControlsTheFishDish
open Catalog

def words : List String := ["פשיטא", "מהו", "דתימא", "הרסנא", "עיקר", "קמ\"ל", "קימחא", "עיקר"]

abbrev dish1548 (flourMain flourRestricted fishRestricted : Bool) := if flourMain then flourRestricted else fishRestricted
def inPassage (p : Person) : Bool := [«rav-yosef-b-chiyya»].contains p

theorem textualCase (f s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 1).take 7 = ["מהו", "דתימא", "הרסנא", "עיקר", "קמ\"ל", "קימחא", "עיקר"]) ∧
    (dish1548 true f s ≠ dish1548 false f s ↔ f ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 5 = ["הרסנא", "עיקר", "קמ\"ל", "קימחא", "עיקר"]) ∧
    (dish1548 m true false = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WhichIngredientControlsTheFishDish
