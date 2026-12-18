import VerifiedTalmud.Catalog
/-! 107a:2. The flag says whether they were inner portions. The Gemara asks. -/
namespace Talmud.OuterPortionsOfferedOutside
open Catalog

def words : List String := ["אשכחן", "מוקטרי", "פנים", "שהעלן", "לחוץ", "מוקטרי", "חוץ", "שהעלן", "לחוץ", "מנין"]

abbrev liable3268 (inner : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["אשכחן", "מוקטרי", "פנים", "שהעלן", "לחוץ"]) ∧
    (liable3268 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["מוקטרי", "חוץ", "שהעלן", "לחוץ", "מנין"]) ∧
    (liable3268 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OuterPortionsOfferedOutside
