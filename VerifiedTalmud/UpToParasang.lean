import VerifiedTalmud.Catalog
/-! 7a:1. Asked. Parasang. -/
namespace Talmud.UpToParasang
open Catalog

def words : List String := ["עד", "כמה", "עד", "פרסה:"]

abbrev distance5197 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["עד", "כמה"]) ∧
    (distance5197 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["עד", "פרסה:"]) ∧
    (distance5197 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UpToParasang
