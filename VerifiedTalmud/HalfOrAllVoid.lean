import VerifiedTalmud.Catalog
/-! 126b:1. Void for half. All. -/
namespace Talmud.HalfOrAllVoid
open Catalog

def words : List String := ["מר", "סבר", "לא", "עשה", "כלום", "בפלגא", "ומר", "סבר", "בכולהו"]

abbrev voidPortion3401 (pappi : Bool) : String := if pappi then "half" else "all"

theorem textualCase  :
    ((words.drop 0).take 6 = ["מר", "סבר", "לא", "עשה", "כלום", "בפלגא"]) ∧
    (voidPortion3401 true = "half") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["ומר", "סבר", "בכולהו"]) ∧
    (voidPortion3401 false = "all") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfOrAllVoid
