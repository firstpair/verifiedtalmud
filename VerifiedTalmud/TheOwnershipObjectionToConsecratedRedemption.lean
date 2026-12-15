import VerifiedTalmud.Catalog
/-! 51a:20. Model ownership as necessary for use of the item in the proposed redemption. The opening objection denies ownership of consecrated property. The fragment stops at the start of a reply. With ownership supplied, the remaining requirements still determine the result. -/
namespace Talmud.TheOwnershipObjectionToConsecratedRedemption
open Catalog

def words : List String := ["ולא", "בהקדשות:", "פשיטא", "לאו", "דידיה", "נינהו", "אימא"]

abbrev eligible77 (owned other : Bool) := owned && other

theorem textualCase (x : Bool) :
    ((words.drop 0).take 6 = ["ולא", "בהקדשות:", "פשיטא", "לאו", "דידיה", "נינהו"]) ∧
    (eligible77 false x = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Bool) :
    ((words.drop 2).take 5 = ["פשיטא", "לאו", "דידיה", "נינהו", "אימא"]) ∧
    (eligible77 true x = x ∧ words.getLast? = some "אימא") := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.TheOwnershipObjectionToConsecratedRedemption
