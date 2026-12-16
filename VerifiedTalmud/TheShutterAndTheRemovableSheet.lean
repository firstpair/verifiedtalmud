import VerifiedTalmud.Catalog
/-! 28a:1. The objection at the end of 27b uses Rabbi Eliezer’s rule. Treat the shutter as incorporated into the structure. The proposed prohibition then turns on failure of the combined tied-and-hanging condition. The owner plans to remove the sheet. With incorporation absent, this specific argument does not establish a prohibition. The larger question remains open. -/
namespace Talmud.TheShutterAndTheRemovableSheet
open Catalog

def words : List String := ["התם", "הוא", "דמבטל", "אבל", "הכא", "דלא", "מבטל", "לא"]

abbrev ground912 (incorporated tiedHanging : Bool) := incorporated && !tiedHanging

theorem textualCase (ready : Bool) :
    ((words.drop 0).take 3 = ["התם", "הוא", "דמבטל"]) ∧
    (ground912 true ready = true ↔ ready = false) := by
  refine ⟨by decide, ?_⟩
  cases ready <;> decide

theorem consequence (ready : Bool) :
    ((words.drop 3).take 5 = ["אבל", "הכא", "דלא", "מבטל", "לא"]) ∧
    (ground912 false ready = false ∧ (ground912 true ready ≠ ground912 false ready ↔ ready = false)) := by
  refine ⟨by decide, ?_⟩
  cases ready <;> decide

end Talmud.TheShutterAndTheRemovableSheet
