import VerifiedTalmud.Catalog
/-! 18b:4–5. Sell flax. Soak flax. -/
namespace Talmud.FlaxSellersCaravans
open Catalog

def paragraph4 : List String := ["איכא", "דאמרי", "היכא", "דמזבני", "כיתנא", "והוא", "שלא", "הוחזקו", "אע\"ג", "דשכיחין", "שיירתא"]
def paragraph5 : List String := ["ואיכא", "דאמרי", "היכא", "דתרו", "כיתנא", "ואע\"ג", "דהוחזקו", "דלא", "שכיחא", "שיירות"]

def words : List String := paragraph4 ++ paragraph5
abbrev versions5549 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 5 = ["איכא", "דאמרי", "היכא", "דמזבני", "כיתנא"]) ∧
    (versions5549 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["ואיכא", "דאמרי", "היכא", "דתרו", "כיתנא"]) ∧
    (versions5549 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FlaxSellersCaravans
