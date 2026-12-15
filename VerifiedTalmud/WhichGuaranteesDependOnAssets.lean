import VerifiedTalmud.Catalog
/-! 50a:1. The first flag singles out the agreed loan case. Both opinions bind the guarantor there. Group ordinary loan surety and unconditional marriage-contract surety as the excerpt does. Assets refer to the principal debtor. -/
namespace Talmud.WhichGuaranteesDependOnAssets
open Catalog

def words : List String := ["קבלן", "דבעל", "חוב", "דברי", "הכל", "משתעבד", "ערב", "דבעל", "חוב", "וקבלן", "דכתובה", "פליגי", "איכא", "למ\"ד", "אע\"ג", "דלית", "ליה", "נכסי", "ללוה", "משתעבד", "ואיכא", "למאן", "דאמר", "אי", "אית", "ליה", "משתעבד", "אי", "לית", "ליה", "לא", "משתעבד"]

abbrev bound (unconditionalLoan requireAssets assets : Bool) := unconditionalLoan || !requireAssets || assets

theorem textualCase (a p : Bool) :
    ((words.drop 0).take 6 = ["קבלן", "דבעל", "חוב", "דברי", "הכל", "משתעבד"]) ∧
    (bound true a p = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 6).take 6 = ["ערב", "דבעל", "חוב", "וקבלן", "דכתובה", "פליגי"] ∧
     (words.drop 23).take 9 = ["אי", "אית", "ליה", "משתעבד", "אי", "לית", "ליה", "לא", "משתעבד"]) ∧
    (bound false true p ≠ bound false false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WhichGuaranteesDependOnAssets
