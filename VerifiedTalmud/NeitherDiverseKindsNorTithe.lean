import VerifiedTalmud.Catalog
/-! 51a:1. None. May be moved; refuted. -/
namespace Talmud.NeitherDiverseKindsNorTithe
open Catalog

def words : List String := ["לא", "משום", "כלאים", "ולא", "משום", "שביעית", "ולא", "משום", "מעשר", "וניטלין", "בשבת", "תיובתא:"]

abbrev movable3664 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 9 = ["לא", "משום", "כלאים", "ולא", "משום", "שביעית", "ולא", "משום", "מעשר"]) ∧
    (movable3664 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["וניטלין", "בשבת", "תיובתא:"]) ∧
    (movable3664 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NeitherDiverseKindsNorTithe
