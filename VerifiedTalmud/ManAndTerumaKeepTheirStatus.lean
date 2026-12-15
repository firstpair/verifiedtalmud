import VerifiedTalmud.Catalog
/-! 4a:10. Kind 0 is the man, 1 the teruma. There the man is left in his presumptive status. Kind 1 is the teruma. The clause teaches that the teruma too keeps its presumptive status, and is not set apart from the man’s case. -/
namespace Talmud.ManAndTerumaKeepTheirStatus
open Catalog

def words : List String := ["מאי", "וכן", "מהו", "דתימא", "התם", "אוקי", "גברא", "אחזקיה", "הכא", "אוקי", "תרומה", "אחזקה", "קמ\"ל:"]

abbrev keepsPurity (kind : Nat) (presumedPure : Bool) : Bool := presumedPure && decide (kind < 2)

theorem textualCase  :
    ((words.drop 4).take 4 = ["התם", "אוקי", "גברא", "אחזקיה"]) ∧
    (keepsPurity 0 true = true ∧ keepsPurity 0 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["הכא", "אוקי", "תרומה", "אחזקה"]) ∧
    (keepsPurity 1 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ManAndTerumaKeepTheirStatus
