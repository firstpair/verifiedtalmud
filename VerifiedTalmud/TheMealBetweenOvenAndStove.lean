import VerifiedTalmud.Catalog
/-! 30b:1. Rav Yehuda reports in Rav’s name on 30a the practice of Rabbi Yehuda son of Ilai. Start with dry bread and salt. The continuation adds the lowly seat and water. The flags track agreement with that description. The final phrase is a comparison. A scene matching the reported practice on the eve of the fast can be represented without assuming an unburied relative. -/
namespace Talmud.TheMealBetweenOvenAndStove
open Catalog

def words : List String := ["בין", "תנור", "לכיריים", "ואוכל", "ושותה", "עליה", "קיתון", "של", "מים", "ודומה", "כמי", "שמתו", "מוטל", "לפניו"]

abbrev resemblance933 (plain lowPlace water : Bool) := plain && lowPlace && water

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["בין", "תנור", "לכיריים"]) else
  false

theorem textualCase (low water : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 9 = ["בין", "תנור", "לכיריים", "ואוכל", "ושותה", "עליה", "קיתון", "של", "מים"]) ∧
    (resemblance933 true low water = true ↔ low = true ∧ water = true) := by
  refine ⟨by decide, ?_⟩
  cases low <;> cases water <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 5 = ["ודומה", "כמי", "שמתו", "מוטל", "לפניו"]) ∧
    (∃ bereaved : Bool, resemblance933 true true true = true ∧ bereaved = false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨false,rfl,rfl⟩

end Talmud.TheMealBetweenOvenAndStove
