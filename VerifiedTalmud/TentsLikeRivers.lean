import VerifiedTalmud.Catalog
/-! 16a:1. Both elevate. From impurity to purity. -/
namespace Talmud.TentsLikeRivers
open Catalog

def words : List String := ["אהלים", "לנחלים", "דכתיב", "(במדבר", "כד,", "ו)", "כנחלים", "נטיו", "כגנות", "עלי", "נהר", "כאהלים", "נטע", "וגו'", "לומר", "לך", "מה", "נחלים", "מעלין", "את", "האדם", "מטומאה", "לטהרה", "אף", "אהלים", "מעלין", "את", "האדם", "מכף", "חובה", "לכף", "זכות:"]

abbrev elevate3756 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["אהלים", "לנחלים"]) ∧
    (elevate3756 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 7 = ["מה", "נחלים", "מעלין", "את", "האדם", "מטומאה", "לטהרה"]) ∧
    (elevate3756 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TentsLikeRivers
