import VerifiedTalmud.Catalog
/-! 135a:1. The flag says whether consecrated. No. -/
namespace Talmud.FirstShearingEverywhere
open Catalog

def words : List String := ["מתני׳", "ראשית", "הגז", "נוהג", "בארץ", "ובחו\"ל", "בפני", "הבית", "ושלא", "בפני", "הבית", "בחולין", "אבל", "לא", "במוקדשים"]

abbrev applies3931 (consecrated : Bool) : Bool := !consecrated

theorem textualCase  :
    ((words.drop 1).take 5 = ["ראשית", "הגז", "נוהג", "בארץ", "ובחו\"ל"]) ∧
    (applies3931 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["בחולין", "אבל", "לא", "במוקדשים"]) ∧
    (applies3931 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstShearingEverywhere
