import VerifiedTalmud.Catalog
/-! 74b:3. Rav Pappa: our tanna left out cooking the dye spices, which was done in the Tabernacle, and listed baking, which was not. The first flag marks cooking spices, the second baking. Our tanna followed the order of making bread. The flag marks baking. -/
namespace Talmud.BakingInPlaceOfCookingSpices
open Catalog

def words : List String := ["והלש", "והאופה:", "אמר", "רב", "פפא", "שבק", "תנא", "דידן", "בישול", "סממנין", "דהוה", "במשכן", "ונקט", "אופה", "תנא", "דידן", "סידורא", "דפת", "נקט"]

abbrev listed (p : Person) (baking : Bool) : Bool := decide (p = «rav-pappa») && baking
abbrev inTabernacle (cookingSpices baking : Bool) : Bool := cookingSpices || !baking

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 2).take 12 = ["אמר", "רב", "פפא", "שבק", "תנא", "דידן", "בישול", "סממנין", "דהוה", "במשכן", "ונקט", "אופה"]) ∧
    (inTabernacle true b = true ∧ inTabernacle false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 14).take 5 = ["תנא", "דידן", "סידורא", "דפת", "נקט"]) ∧
    (listed «rav-pappa» b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BakingInPlaceOfCookingSpices
