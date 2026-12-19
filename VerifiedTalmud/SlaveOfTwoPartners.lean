import VerifiedTalmud.Catalog
/-! 42a:1. Two partners. All agree. -/
namespace Talmud.SlaveOfTwoPartners
open Catalog

def words : List String := ["בעבד", "של", "שני", "שותפין", "ודברי", "הכל"]

abbrev agree5204 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["בעבד", "של", "שני", "שותפין"]) ∧
    (agree5204 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 2 = ["ודברי", "הכל"]) ∧
    (agree5204 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaveOfTwoPartners
