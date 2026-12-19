import VerifiedTalmud.Catalog
/-! 7a:1. The flag says whose view; not redeemed. Redeemed. -/
namespace Talmud.UnblemishedRedeemed
open Catalog

def words : List String := ["לדברי", "ר'", "שמעון", "אין", "נפדין", "תמימים", "לדברי", "חכמים", "נפדין", "תמימין"]

abbrev redeemed4334 (shimon : Bool) : Bool := !shimon

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 2 = ["ר'", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 6 = ["לדברי", "ר'", "שמעון", "אין", "נפדין", "תמימים"]) ∧
    (redeemed4334 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 4 = ["לדברי", "חכמים", "נפדין", "תמימין"]) ∧
    (redeemed4334 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnblemishedRedeemed
