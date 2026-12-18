import VerifiedTalmud.Catalog
/-! 114a:1. The flag says whether it was consecrated first. Consecrated, then copulated. -/
namespace Talmud.ConsecratedThenCopulated
open Catalog

def words : List String := ["בשלמא", "רובע", "ונרבע", "משכחת", "ליה", "דאקדשינהו", "מעיקרא", "והדר", "רבעו"]

abbrev found2711 (consecratedFirst : Bool) : Bool := consecratedFirst

theorem textualCase  :
    ((words.drop 0).take 5 = ["בשלמא", "רובע", "ונרבע", "משכחת", "ליה"]) ∧
    (found2711 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["דאקדשינהו", "מעיקרא", "והדר", "רבעו"]) ∧
    (found2711 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConsecratedThenCopulated
