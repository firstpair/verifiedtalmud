import VerifiedTalmud.Catalog
/-! 45b:1. The question begins on 45a with Rabbi Meir. Restrict the comparison to the unpaid bailee and renter. His proposed classification predicts exemption for both. The cited exception explicitly covers only the unpaid custodian. Within the comparison the mismatch concerns the renter alone. -/
namespace Talmud.TheMissingRenterException
open Catalog

def words : List String := ["דאמר", "שוכר", "כשומר", "חנם", "דמי", "ליתני", "חוץ", "משומר", "חנם", "והשוכר"]

abbrev named496 (renter : Bool) := !renter
abbrev expected496 (likeUnpaid renter : Bool) := !renter || likeUnpaid

theorem textualCase (r : Bool) :
    ((words.drop 0).take 5 = ["דאמר", "שוכר", "כשומר", "חנם", "דמי"]) ∧
    (expected496 true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 5).take 5 = ["ליתני", "חוץ", "משומר", "חנם", "והשוכר"]) ∧
    (named496 r ≠ expected496 true r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheMissingRenterException
