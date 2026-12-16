import VerifiedTalmud.Catalog
/-! 107b:8. The concern is inadvertent contact with the food. Knowledge that the attendant washed removes this particular obstacle. Compare the occupation-specific objection with a proposed universal objection based solely on missing knowledge. They differ for an unoccupied recipient when washing is unknown. -/
namespace Talmud.TheOccupiedAttendantAndHandwashing
open Catalog

def words : List String := ["מכל", "מקום", "הא", "קאמר", "אא\"כ", "יודע", "שנטל", "ידיו", "שאני", "שמש", "דטריד"]

abbrev objection164 (occupied knows : Bool) := occupied && !knows

theorem textualCase (k : Bool) :
    ((words.drop 4).take 4 = ["אא\"כ", "יודע", "שנטל", "ידיו"] ∧
     (words.drop 8).take 3 = ["שאני", "שמש", "דטריד"]) ∧
    (objection164 true k = false ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (o k : Bool) :
    ((words.drop 8).take 3 = ["שאני", "שמש", "דטריד"]) ∧
    (objection164 o k ≠ (!k) ↔ o = false ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases k <;> decide

end Talmud.TheOccupiedAttendantAndHandwashing
