import VerifiedTalmud.Catalog
/-! 54a:1. Blesses. Who performed miracles here. -/
namespace Talmud.MiraclesForOurFathersHere
open Catalog

def words : List String := ["מתני׳", "הרואה", "מקום", "שנעשו", "בו", "נסים", "לישראל", "אומר", "ברוך", "שעשה", "נסים", "לאבותינו", "במקום", "הזה", "מקום", "שנעקרה", "ממנו", "עכו\"ם", "אומר", "ברוך", "שעקר", "עכו\"ם", "מארצנו"]

abbrev blesses3570 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 6 = ["הרואה", "מקום", "שנעשו", "בו", "נסים", "לישראל"]) ∧
    (blesses3570 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 6 = ["ברוך", "שעשה", "נסים", "לאבותינו", "במקום", "הזה"]) ∧
    (blesses3570 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MiraclesForOurFathersHere
