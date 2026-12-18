import VerifiedTalmud.Catalog
/-! 88a:9. The flag says whether he lifted them. He did not acquire. -/
namespace Talmud.SelectedVegetablesInTheMarket
open Catalog

def words : List String := ["ת\"ר", "הלוקח", "ירק", "מן", "השוק", "ובירר", "והניח", "אפילו", "כל", "היום", "כולו", "לא", "קנה", "ולא", "נתחייב", "במעשר"]

abbrev acquired2658 (lifted : Bool) : Bool := lifted

theorem textualCase  :
    ((words.drop 1).take 6 = ["הלוקח", "ירק", "מן", "השוק", "ובירר", "והניח"]) ∧
    (acquired2658 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 9 = ["אפילו", "כל", "היום", "כולו", "לא", "קנה", "ולא", "נתחייב", "במעשר"]) ∧
    (acquired2658 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SelectedVegetablesInTheMarket
