import VerifiedTalmud.Catalog
/-! 10a:17. Leaves. Also. -/
namespace Talmud.InnerGoatLeavesRemainder
open Catalog

def words : List String := ["ואילו", "שעיר", "הנעשה", "בפנים", "שיירה", "וכפרתן", "נמי", "שיירה:"]

abbrev remainder5634 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואילו", "שעיר", "הנעשה", "בפנים", "שיירה"]) ∧
    (remainder5634 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["וכפרתן", "נמי", "שיירה:"]) ∧
    (remainder5634 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InnerGoatLeavesRemainder
