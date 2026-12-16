import VerifiedTalmud.Catalog
/-! 24a:11. Count the mother as depth one in the question about ancestors. The answer assumes supervision throughout the relevant interval. The response declines to extend this particular concern to depth two. It makes no claim about the facts at that depth. -/
namespace Talmud.TheLimitOfTheAncestralConcern
open Catalog

def words : List String := ["אימא", "ישראל", "היו", "משמרין", "אותה", "לאמא", "משעה", "שנוצרה", "וניחוש", "דילמא", "רבעוה", "לאמא", "דאמא", "כולי", "האי", "לא", "חיישינן"]

abbrev outstanding463 (depth : Nat) (guarded : Bool) := depth = 1 ∧ guarded = false

theorem textualCase (g : Bool) :
    ((words.drop 0).take 8 = ["אימא", "ישראל", "היו", "משמרין", "אותה", "לאמא", "משעה", "שנוצרה"]) ∧
    (outstanding463 1 g ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    ((words.drop 8).take 9 = ["וניחוש", "דילמא", "רבעוה", "לאמא", "דאמא", "כולי", "האי", "לא", "חיישינן"]) ∧
    (¬ outstanding463 2 g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TheLimitOfTheAncestralConcern
