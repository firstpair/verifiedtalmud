import VerifiedTalmud.Catalog
/-! 52a:1. He refrains there so as not to cause dispute by deviating from local practice. The ruling is reported in the name of Rav Ami, taken as Rabbi Ammi. -/
namespace Talmud.LaborInSettlementAndDesert
open Catalog

def words : List String := ["ביישוב", "לא", "עבידנא", "מפני", "שינוי", "המחלוקת", "במדבר", "מאי", "א\"ל", "הכי", "אמר", "רב", "אמי", "ביישוב", "אסור", "במדבר", "מותר"]

abbrev mayWork (inSettlement localsRefrain : Bool) := !(inSettlement && localsRefrain)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 10).take 3 = ["אמר", "רב", "אמי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 0).take 6 = ["ביישוב", "לא", "עבידנא", "מפני", "שינוי", "המחלוקת"]) ∧
    (mayWork true r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 13).take 4 = ["ביישוב", "אסור", "במדבר", "מותר"]) ∧
    (mayWork false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LaborInSettlementAndDesert
