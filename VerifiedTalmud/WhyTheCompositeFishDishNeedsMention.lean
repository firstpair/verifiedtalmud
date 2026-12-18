import VerifiedTalmud.Catalog
import VerifiedTalmud.SaltedFishPreparation
import VerifiedTalmud.PrincipalIngredientOfFishDish
/-! 16a:18. Join the question to Rav’s premise and Rav Yosef’s distinction at 16a:17. Assume salted fish and roasting, with the composite dish excluded from the latter route. The unfinished phrase leads into 16b:1. Test the rejected priority of fish fat against the accepted priority of flour, using the next paragraph’s model. -/
namespace Talmud.WhyTheCompositeFishDishNeedsMention
open Catalog

def words : List String := ["פשיטא", "מהו", "דתימא"]

abbrev prior1620 := Talmud.SaltedFishPreparation.test
abbrev next1620 := Talmud.PrincipalIngredientOfFishDish.cooking525
def inPassage (p : Person) : Bool := [«rav»,«rav-yosef-b-chiyya»].contains p

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 3 = ["פשיטא", "מהו", "דתימא"]) ∧
    (prior1620 «rav» True True True ∧ ¬ prior1620 «rav-yosef-b-chiyya» True True True) := by
  refine ⟨by decide, ?_⟩
  simp [prior1620, Talmud.SaltedFishPreparation.test, «rav», «rav-yosef-b-chiyya»]

theorem consequence (c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 1).take 2 = ["מהו", "דתימא"]) ∧
    (next1620 false c ≠ next1620 true c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WhyTheCompositeFishDishNeedsMention
