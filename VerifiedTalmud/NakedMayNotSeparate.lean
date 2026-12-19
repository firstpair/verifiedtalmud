import VerifiedTalmud.Catalog
/-! 114b:1. May not separate teruma. No nakedness. -/
namespace Talmud.NakedMayNotSeparate
open Catalog

def words : List String := ["מנין", "לערום", "שלא", "יתרום", "דכתיב", "(דברים", "כג,", "טו)", "ולא", "יראה", "בך", "ערות", "דבר"]

abbrev separate4099 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["מנין", "לערום", "שלא", "יתרום"]) ∧
    (separate4099 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["ולא", "יראה", "בך", "ערות", "דבר"]) ∧
    (separate4099 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NakedMayNotSeparate
