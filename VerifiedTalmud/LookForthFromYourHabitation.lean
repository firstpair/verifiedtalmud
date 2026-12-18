import VerifiedTalmud.Catalog
/-! 39b:1. The flag says whether the blessing was promised. “Look forth from Your holy habitation.” -/
namespace Talmud.LookForthFromYourHabitation
open Catalog

def words : List String := ["מה", "שהבטחתנו", "(דברים", "כו,", "טו)", "השקיפה", "ממעון", "קדשך", "מן", "השמים", "וגו'"]

abbrev promised3114 (blessing : Bool) : Bool := blessing

theorem textualCase  :
    ((words.drop 0).take 2 = ["מה", "שהבטחתנו"]) ∧
    (promised3114 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["השקיפה", "ממעון", "קדשך", "מן", "השמים"]) ∧
    (promised3114 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LookForthFromYourHabitation
