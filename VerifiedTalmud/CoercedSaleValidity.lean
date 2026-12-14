import VerifiedTalmud.Catalog
/-! 47b:7. The flags record pressure from the seller’s own needs and pressure applied by others. The objection suggests that pressure from others may be different. -/
namespace Talmud.CoercedSaleValidity
open Catalog

def words : List String := ["אמר", "רב", "הונא", "תליוהו", "וזבין", "זביניה", "זביני", "מאי", "טעמא", "כל", "דמזבין", "איניש", "אי", "לאו", "דאניס", "לא", "הוה", "מזבין", "ואפילו", "הכי", "זביניה", "זביני", "ודילמא", "שאני", "אונסא", "דנפשיה", "מאונסא", "דאחריני", "אלא", "כדתניא"]

abbrev hunaValid (_own _external : Bool) := true
abbrev objection (_own external : Bool) := !external

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 1 = ["הונא"]) else
  false

theorem textualCase (s o : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 3).take 4 = ["תליוהו", "וזבין", "זביניה", "זביני"]) ∧
    (hunaValid s o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

theorem consequence (s o : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 22).take 6 = ["ודילמא", "שאני", "אונסא", "דנפשיה", "מאונסא", "דאחריני"]) ∧
    (hunaValid s o ≠ objection s o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

end Talmud.CoercedSaleValidity
