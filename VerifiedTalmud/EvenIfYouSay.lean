import VerifiedTalmud.Catalog
/-! 12b:23. The flag says whether a concession is made. Yes, for the sake of argument. -/
namespace Talmud.EvenIfYouSay
open Catalog

def words : List String := ["אם", "תימצי", "לומר"]

abbrev granted2538 (concession : Bool) : Bool := concession

theorem textualCase  :
    ((words.drop 0).take 2 = ["אם", "תימצי"]) ∧
    (granted2538 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["לומר"]) ∧
    (granted2538 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvenIfYouSay
