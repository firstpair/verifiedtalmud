import VerifiedTalmud.Catalog
/-! 3a:4. The end. The watch. -/
namespace Talmud.UntilEndOfWatch
open Catalog

def words : List String := ["עד", "סוף", "האשמורה:"]

abbrev endWatch4045 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["עד"]) ∧
    (endWatch4045 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["סוף", "האשמורה:"]) ∧
    (endWatch4045 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntilEndOfWatch
