import VerifiedTalmud.Catalog
/-! 38a:1. The flag says whether with the forewarned ox. The forewarned. -/
namespace Talmud.OfAnotherWithTheForewarned
open Catalog

def words : List String := ["דאם", "כן", "נכתוב", "קרא", "להאי", "רעהו", "גבי", "מועד:"]

abbrev placement3319 (forewarned : Bool) : Bool := forewarned

theorem textualCase  :
    ((words.drop 0).take 6 = ["דאם", "כן", "נכתוב", "קרא", "להאי", "רעהו"]) ∧
    (placement3319 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 2 = ["גבי", "מועד:"]) ∧
    (placement3319 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OfAnotherWithTheForewarned
