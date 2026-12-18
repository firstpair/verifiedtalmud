import VerifiedTalmud.Catalog
import VerifiedTalmud.RavaSeparatesDeliveryFromEnforcement
/-! 71a:1. Continue the explicit argument at 70b:17–18. Use the earlier agreement and delivery pattern for the sale. In this example the agreement is fixed and transfer means effective conveyance. Assume the consideration was agreed. The bar in Rava’s example concerns enforcing that obligation. It does not eliminate the transfer that triggers the separate theft payment. -/
namespace Talmud.EffectOfTheTransferDespiteNonenforcement
open Catalog

def words : List String := ["אפילו", "הכי", "כיון", "דקא", "מקני", "ליה", "בהכי", "הויא", "מכירה:"]

abbrev sale1483 (agreement transfer : Bool) := Talmud.RavaSeparatesDeliveryFromEnforcement.fee agreement transfer
abbrev collectible1483 (owed barred : Bool) := owed && !barred

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אפילו", "הכי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 9 = ["אפילו", "הכי", "כיון", "דקא", "מקני", "ליה", "בהכי", "הויא", "מכירה:"]) ∧
    (sale1483 true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 7 = ["כיון", "דקא", "מקני", "ליה", "בהכי", "הויא", "מכירה:"]) ∧
    ((sale1483 true t = true ∧ collectible1483 true b = false) ↔ t = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases b <;> decide

end Talmud.EffectOfTheTransferDespiteNonenforcement
