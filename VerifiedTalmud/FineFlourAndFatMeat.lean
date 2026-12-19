import VerifiedTalmud.Catalog
/-! 42b:1. Fine flour, fat meat. Very old wine. -/
namespace Talmud.FineFlourAndFatMeat
open Catalog

def words : List String := ["דסמידא", "בשר", "שמן", "דצפירתא", "דלא", "אפתח", "יין", "ישן", "עתיק", "עתיקי"]

abbrev beneficial3761 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["דסמידא", "בשר", "שמן"]) ∧
    (beneficial3761 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["יין", "ישן", "עתיק", "עתיקי"]) ∧
    (beneficial3761 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FineFlourAndFatMeat
