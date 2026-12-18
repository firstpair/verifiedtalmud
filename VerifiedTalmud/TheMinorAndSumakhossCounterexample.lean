import VerifiedTalmud.Catalog
import VerifiedTalmud.MinorShutTheDoors
/-! 112b:1. Rabbi Yirmeya objects to Rabbi Avin’s premise from 112a. In the minor case compare liability under the cited teaching and the exemption under Sumakhos. Assume the proposed inference for testing only. The aligned dialogue identifies Yirmeya’s protest. His reply contests adoption of the disputed view. No universal ruling is inferred. -/
namespace Talmud.TheMinorAndSumakhossCounterexample
open Catalog

def words : List String := ["שלא", "בפני", "בעל", "דין", "ולא", "והא", "קתני", "בין", "גדולים", "בין", "קטנים", "חייבין", "א\"ל", "הרי", "מחלוקת", "סומכוס", "בצידך", "אמר", "איכפל", "כולי", "עלמא", "וקאי", "כסומכוס", "לאפקוען", "לדידי"]

abbrev receives1617 := Talmud.MinorShutTheDoors.accepted
abbrev pay1617 (sumakhos adult : Bool) := !sumakhos || adult
def inPassage (p : Person) : Bool := [«rabbi-yirmeyah»,«rabbi-avin-(ravin)»,«sumkhos»].contains p

theorem textualCase (s p : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 0).take 12 = ["שלא", "בפני", "בעל", "דין", "ולא", "והא", "קתני", "בין", "גדולים", "בין", "קטנים", "חייבין"] ∧
     (words.drop 13).take 4 = ["הרי", "מחלוקת", "סומכוס", "בצידך"]) ∧
    ((pay1617 s false = true → receives1617 false p = true) ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 17).take 8 = ["אמר", "איכפל", "כולי", "עלמא", "וקאי", "כסומכוס", "לאפקוען", "לדידי"]) ∧
    (pay1617 true a ≠ pay1617 false a ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheMinorAndSumakhossCounterexample
