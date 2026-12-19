import VerifiedTalmud.Catalog
/-! 43a:1. The flag says whether unchanged. Valid. -/
namespace Talmud.FortyDayWoolChanged
open Catalog

def words : List String := ["בן", "ארבעים", "יום", "ותרי", "לה", "בגווייהו", "מאורתא", "ועד", "לצפרא", "איפרד", "חזותיה", "פסולה", "לא", "איפרד", "חזותיה", "כשרה"]

abbrev valid5362 (unchanged : Bool) : Bool := unchanged

theorem textualCase  :
    ((words.drop 9).take 3 = ["איפרד", "חזותיה", "פסולה"]) ∧
    (valid5362 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 4 = ["לא", "איפרד", "חזותיה", "כשרה"]) ∧
    (valid5362 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FortyDayWoolChanged
