import VerifiedTalmud.Catalog
/-! 48a:6. Only the purchase from the usurper followed by purchase from the owner is classified here. Test the proposal that compulsion suffices to effect transfer, holding the cited sequence fixed. The objection leaves its resolution open. -/
namespace Talmud.CoercionAndTheSecondPurchase
open Catalog

def words : List String := ["מותיב", "רב", "המנונא", "לקח", "מסיקריקון", "וחזר", "ולקח", "מבעל", "הבית", "מקחו", "בטל", "ואמאי", "התם", "נמי", "נימא", "אגב", "אונסיה", "גמר", "ומקני"]

abbrev proposed (forced willing : Bool) := forced || willing
abbrev citedSale (firstSicarius thenOwner : Bool) : Option Bool := if firstSicarius && thenOwner then some false else none

theorem textualCase (s o : Bool) :
    ((words.drop 3).take 8 = ["לקח", "מסיקריקון", "וחזר", "ולקח", "מבעל", "הבית", "מקחו", "בטל"]) ∧
    (citedSale s o = some false ↔ s = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

theorem consequence (w : Bool) :
    ((words.drop 9).take 2 = ["מקחו", "בטל"] ∧
     (words.drop 15).take 4 = ["אגב", "אונסיה", "גמר", "ומקני"]) ∧
    (some (proposed true w) ≠ citedSale true true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.CoercionAndTheSecondPurchase
