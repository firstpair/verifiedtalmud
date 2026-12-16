import VerifiedTalmud.Catalog
/-! 36a:1. Use two live possibilities for the source of the blemish. Rabbi Meir’s concern can be represented without ruling out the innocent possibility. With the culpable explanation still possible, the conclusion requires eliminating the innocent alternative. The question rejects assuming that stronger premise. -/
namespace Talmud.MeirOnSuspicionAndEstablishedConduct
open Catalog

def words : List String := ["אימר", "דא\"ר", "מאיר", "לחששא", "לאחזוקינהו", "מי", "אמר"]

abbrev live152 (innocent culpable : Bool) := innocent || culpable
abbrev established152 (innocent culpable : Bool) := !innocent && culpable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 2 = ["דא\"ר", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["אימר", "דא\"ר", "מאיר", "לחששא"] ∧
     (words.drop 4).take 3 = ["לאחזוקינהו", "מי", "אמר"]) ∧
    (live152 true true = true ∧ established152 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 4 = ["לחששא", "לאחזוקינהו", "מי", "אמר"]) ∧
    (established152 i true = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.MeirOnSuspicionAndEstablishedConduct
