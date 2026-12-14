import VerifiedTalmud.Catalog
/-! 48a:5. The first flag marks one who bought the tree with its land, the second a time when the Jubilee is practiced. He brings first fruits and recites; one who bought the tree alone is not covered here. The flags are as above. On his view the mishna speaks of a time when the Jubilee is not practiced, so the purchase is permanent; when the land returns at the Jubilee he would not recite. Reish Lakish is named only in the English. -/
namespace Talmud.TreeAndItsLandWithoutJubilee
open Catalog

def words : List String := ["ת\"ש", "הקונה", "אילן", "וקרקעו", "מביא", "וקורא", "הכא", "במאי", "עסקינן", "בזמן", "שאין", "היובל", "נוהג"]

abbrev bringsAndRecites (boughtTreeAndLand jubileeInForce : Bool) := boughtTreeAndLand && !jubileeInForce

theorem textualCase (j : Bool) :
    ((words.drop 1).take 5 = ["הקונה", "אילן", "וקרקעו", "מביא", "וקורא"]) ∧
    (bringsAndRecites true false = true ∧ bringsAndRecites false j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (j : Bool) :
    ((words.drop 9).take 4 = ["בזמן", "שאין", "היובל", "נוהג"]) ∧
    (bringsAndRecites true true = false ∧ bringsAndRecites false j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.TreeAndItsLandWithoutJubilee
