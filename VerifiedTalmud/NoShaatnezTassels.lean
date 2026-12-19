import VerifiedTalmud.Catalog
/-! 4a:1. No shaatnez. Tassels. -/
namespace Talmud.NoShaatnezTassels
open Catalog

def words : List String := ["דכתיב", "(דברים", "כב,", "יא)", "לא", "תלבש", "שעטנז", "גדילים", "תעשה", "לך"]

abbrev adjacent4374 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 3 = ["לא", "תלבש", "שעטנז"]) ∧
    (adjacent4374 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["גדילים", "תעשה", "לך"]) ∧
    (adjacent4374 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoShaatnezTassels
