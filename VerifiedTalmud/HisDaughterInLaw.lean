import VerifiedTalmud.Catalog
/-! 21a:21. Among Rav’s list, his daughter-in-law. Only she is named here. -/
namespace Talmud.HisDaughterInLaw
open Catalog

def words : List String := ["כלתו"]

abbrev listed2582 (relative : String) : Bool := relative == "daughter-in-law"

theorem textualCase  :
    ((words.drop 0).take 1 = ["כלתו"]) ∧
    (listed2582 "daughter-in-law" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["כלתו"]) ∧
    (listed2582 "aunt" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HisDaughterInLaw
