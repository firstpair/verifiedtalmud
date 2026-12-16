import VerifiedTalmud.Catalog
/-! 78a:11. When the empty center interrupts the surface, a suitable covering supplies the usable area. Hold the required dimensions fixed. The analogy concerns potential use. With a suitable board, an initially interrupted surface becomes as usable as an uninterrupted one. -/
namespace Talmud.AUsableSurfaceAcrossTheGap
open Catalog

def words : List String := ["ואמאי", "הא", "לא", "משתמש", "ליה", "אלא", "מאי", "אית", "לך", "למימר", "דמנח", "מידי", "ומשתמש", "הכא", "נמי", "דמנח", "מידי", "ומשתמש"]

abbrev usable599 (continuous covered : Bool) := continuous || covered

theorem textualCase (c : Bool) :
    ((words.drop 0).take 5 = ["ואמאי", "הא", "לא", "משתמש", "ליה"] ∧
     (words.drop 10).take 3 = ["דמנח", "מידי", "ומשתמש"]) ∧
    (usable599 false c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    ((words.drop 13).take 5 = ["הכא", "נמי", "דמנח", "מידי", "ומשתמש"]) ∧
    (usable599 s true = usable599 true false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AUsableSurfaceAcrossTheGap
