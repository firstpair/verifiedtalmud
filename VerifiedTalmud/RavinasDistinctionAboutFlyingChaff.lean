import VerifiedTalmud.Catalog
/-! 26a:4. Both cases involve material traveling away from its source. Ravina is left unnumbered. The second field records a preference that the material travel away, present for the spark and absent for chaff. -/
namespace Talmud.RavinasDistinctionAboutFlyingChaff
open Catalog

def words : List String := ["ולרבינא", "מאי", "שנא", "מגץ", "היוצא", "מתחת", "הפטיש", "והזיק", "דחייב", "לשלם", "התם", "ניחא", "ליה", "דליזל", "הכא", "לא", "ניחא", "ליה", "דליזל:"]

abbrev flight375 (spark : Bool) := (true,spark)

theorem textualCase  :
    ((words.drop 0).take 10 = ["ולרבינא", "מאי", "שנא", "מגץ", "היוצא", "מתחת", "הפטיש", "והזיק", "דחייב", "לשלם"]) ∧
    ((flight375 true).1 = true ∧ (flight375 false).1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 9 = ["התם", "ניחא", "ליה", "דליזל", "הכא", "לא", "ניחא", "ליה", "דליזל:"]) ∧
    ((flight375 true).2 = true ∧ (flight375 false).2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavinasDistinctionAboutFlyingChaff
