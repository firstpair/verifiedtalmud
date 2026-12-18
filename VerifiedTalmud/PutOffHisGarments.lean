import VerifiedTalmud.Catalog
/-! 23b:4. The flag says whether he removes ashes. Like Yom Kippur, exchanging holy for profane. -/
namespace Talmud.PutOffHisGarments
open Catalog

def words : List String := ["ת\"ר", "(ויקרא", "ו,", "ד)", "ופשט", "ולבש", "בגדים", "אחרים", "והוציא", "את", "הדשן", "שומעני", "כדרך", "יום", "הכפורים", "שפושט", "בגדי", "קודש", "ולובש", "בגדי", "חול"]

abbrev garments2705 (removingAshes : Bool) : String := if removingAshes then "lesser" else "holy"

theorem textualCase  :
    ((words.drop 4).take 7 = ["ופשט", "ולבש", "בגדים", "אחרים", "והוציא", "את", "הדשן"]) ∧
    (garments2705 true = "lesser") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["שומעני", "כדרך", "יום", "הכפורים"]) ∧
    (garments2705 false = "holy") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PutOffHisGarments
