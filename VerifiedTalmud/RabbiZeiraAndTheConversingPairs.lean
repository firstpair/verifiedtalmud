import VerifiedTalmud.Catalog
/-! 119b:1. Rabbi Zeira is named at the end of 119a. He seeks pairs of scholars. The aligned gloss connects his plea to preserving time for Shabbat delight. Assume the chosen interval for delight fits if they stop now. Contrast an immediate departure with finishing the conversation. The interval for delight is a parameter in this illustration, not a prescribed duration. -/
namespace Talmud.RabbiZeiraAndTheConversingPairs
open Catalog

def words : List String := ["מהדר", "אזוזי", "זוזי", "דרבנן", "א\"ל", "במטותא", "מינייכו", "לא", "תחללוניה"]

abbrev leavesTime875 (remaining conversation delight : Nat) := conversation + delight ≤ remaining

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 4 = ["מהדר", "אזוזי", "זוזי", "דרבנן"]) else
  false

theorem textualCase (remaining talk delight : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 0).take 4 = ["מהדר", "אזוזי", "זוזי", "דרבנן"]) ∧
    (delight ≤ remaining → (¬ leavesTime875 remaining talk delight ↔ remaining - delight < talk)) := by
  refine ⟨by decide, ?_⟩
  unfold leavesTime875
  omega

theorem consequence (remaining talk delight : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 5).take 4 = ["במטותא", "מינייכו", "לא", "תחללוניה"]) ∧
    (leavesTime875 remaining 0 delight ∧ ¬ leavesTime875 remaining talk delight ↔ delight ≤ remaining ∧ remaining < talk + delight) := by
  refine ⟨by decide, ?_⟩
  unfold leavesTime875
  omega

end Talmud.RabbiZeiraAndTheConversingPairs
