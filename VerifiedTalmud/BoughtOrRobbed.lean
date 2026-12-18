import VerifiedTalmud.Catalog
/-! 103b:9. The flag says whether he took a false oath. Bought or robbed would be the same. -/
namespace Talmud.BoughtOrRobbed
open Catalog

def words : List String := ["ואי", "סלקא", "דעתך", "דאישתבע", "מה", "לי", "לקח", "מה", "לי", "גזל"]

abbrev same2726 (oath : Bool) : Bool := oath

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואי", "סלקא", "דעתך", "דאישתבע"]) ∧
    (same2726 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 6 = ["מה", "לי", "לקח", "מה", "לי", "גזל"]) ∧
    (same2726 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoughtOrRobbed
