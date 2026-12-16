import VerifiedTalmud.Catalog
/-! 43a:6. The first flag selects the human list. The second selects the wart instead of the two eye conditions. This records explicit mention only. The eye conditions supply the reverse example, so neither explicit list contains the other. -/
namespace Talmud.GapsInTheTwoListsOfBlemishes
open Catalog

def words : List String := ["גמ׳", "אמאי", "והאיכא", "יבלת", "דלא", "כתיב", "באורייתא", "באדם", "ותו", "דק", "תבלול", "דלא", "כתיבי", "בבהמה"]

abbrev listed279 (person wart : Bool) := person != wart

theorem textualCase  :
    ((words.drop 3).take 5 = ["יבלת", "דלא", "כתיב", "באורייתא", "באדם"]) ∧
    (listed279 true true = false ∧ listed279 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["דק", "תבלול", "דלא", "כתיבי", "בבהמה"]) ∧
    (listed279 false false = false ∧ listed279 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GapsInTheTwoListsOfBlemishes
