import VerifiedTalmud.Catalog
/-! 31b:1. Stays. The fool. -/
namespace Talmud.LandWithTheFool
open Catalog

def words : List String := ["וארעא", "אוקמא", "בחזקת", "בר", "שטיא"]

abbrev fool4320 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["וארעא"]) ∧
    (fool4320 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["אוקמא", "בחזקת", "בר", "שטיא"]) ∧
    (fool4320 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LandWithTheFool
