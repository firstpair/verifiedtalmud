import VerifiedTalmud.Catalog
/-! 69a:6. The flag says whether it is plastered. Yes. -/
namespace Talmud.UnplasteredWatchStation
open Catalog

def words : List String := ["ואת", "השומירה", "שאינה", "עשויה", "בטיט:", "אע\"ג", "דלא", "קביעא", "בארעא:", "ואת", "החרוב", "שאינו", "מורכב", "ואת", "בתולת", "השקמה:", "אע\"ג", "דאלימי:"]

abbrev sold3313 (plastered : Bool) : Bool := !plastered

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואת", "השומירה", "שאינה", "עשויה", "בטיט:"]) ∧
    (sold3313 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["אע\"ג", "דלא", "קביעא", "בארעא:"]) ∧
    (sold3313 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnplasteredWatchStation
