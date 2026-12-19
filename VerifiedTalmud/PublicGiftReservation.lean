import VerifiedTalmud.Catalog
/-! 7a:21. Even where a reservation is suspected, the teaching allows the gift upon full transfer to the community. Distinguish speculation from an actual incomplete transfer. Only the latter defeats the transfer condition. The continuation is 7b:1. -/
namespace Talmud.PublicGiftReservation
open Catalog

def words : List String := ["פשיטא", "מהו", "דתימא", "ליחוש", "שמא"]

def context7bp1 : List String := ["לא", "ימסרם", "לצבור", "יפה", "יפה", "קא", "משמע", "לן"]
def accept (completeTransfer _mereConcern : Bool) : Bool := completeTransfer

theorem textualCase  :
    ((words.drop 0).take 5 = ["פשיטא", "מהו", "דתימא", "ליחוש", "שמא"]) ∧
    ((context7bp1.drop 0).take 8 = ["לא", "ימסרם", "לצבור", "יפה", "יפה", "קא", "משמע", "לן"] ∧ (accept true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (completeTransfer _mereConcern : Bool) :
    ((words.drop 0).take 5 = ["פשיטא", "מהו", "דתימא", "ליחוש", "שמא"]) ∧
    ((context7bp1.drop 0).take 8 = ["לא", "ימסרם", "לצבור", "יפה", "יפה", "קא", "משמע", "לן"] ∧ (accept completeTransfer _mereConcern = true ↔ completeTransfer = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases completeTransfer <;> cases _mereConcern <;> decide

end Talmud.PublicGiftReservation
