import VerifiedTalmud.Catalog
/-! 50a:1. Rav Nahman’s question on the previous page continues here. The proposed Babylonian position combines abstention with recognition of an effective seal. This is the proposed local treatment of the particular fat eaten in the Land of Israel. The two predicates record different judgments. -/
namespace Talmud.StringencyAndTheAbomasumSeal
open Catalog

def words : List String := ["ולדידן", "מיסתם", "נמי", "לא", "סתים"]

abbrev compatible579 (localPermit seals : Bool) := !localPermit && seals

theorem textualCase  :
    ((words.drop 0).take 5 = ["ולדידן", "מיסתם", "נמי", "לא", "סתים"]) ∧
    (compatible579 false true = true ∧ compatible579 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 0).take 5 = ["ולדידן", "מיסתם", "נמי", "לא", "סתים"]) ∧
    (compatible579 false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StringencyAndTheAbomasumSeal
