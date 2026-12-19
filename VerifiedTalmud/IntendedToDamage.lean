import VerifiedTalmud.Catalog
/-! 35a:7. Intended damage. Liable. -/
namespace Talmud.IntendedToDamage
open Catalog

def words : List String := ["כגון", "שנתכוון", "להזיק", "דאמר", "מר", "נתכוון", "להזיק", "אע\"פ", "שלא", "נתכוון", "לבייש"]

abbrev embarrass5305 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["כגון", "שנתכוון", "להזיק"]) ∧
    (embarrass5305 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 6 = ["נתכוון", "להזיק", "אע\"פ", "שלא", "נתכוון", "לבייש"]) ∧
    (embarrass5305 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IntendedToDamage
