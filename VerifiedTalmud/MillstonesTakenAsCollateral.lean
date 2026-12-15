import VerifiedTalmud.Catalog
/-! 115a:15. The flags say he took the upper and the lower millstone; each is a vessel. The flag says the item is used to prepare food; any such item is barred, not only millstones. -/
namespace Talmud.MillstonesTakenAsCollateral
open Catalog

def words : List String := ["מתני׳", "החובל", "את", "הריחים", "עובר", "משום", "לא", "תעשה", "וחייב", "משום", "שני", "כלים", "שנאמר", "(דברים", "כד,", "ו)", "לא", "יחבול", "ריחים", "ורכב", "ולא", "ריחים", "ורכב", "בלבד", "אמרו", "אלא", "כל", "דבר", "שעושין", "בו", "אוכל", "נפש", "שנאמר", "כי", "נפש", "הוא", "חובל:"]

abbrev violations (upper lower : Bool) : Nat := (if upper then 1 else 0) + (if lower then 1 else 0)
abbrev barredPledge (foodPrep : Bool) : Bool := foodPrep

theorem textualCase  :
    ((words.drop 8).take 4 = ["וחייב", "משום", "שני", "כלים"]) ∧
    (violations true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 25).take 7 = ["אלא", "כל", "דבר", "שעושין", "בו", "אוכל", "נפש"]) ∧
    (barredPledge a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MillstonesTakenAsCollateral
