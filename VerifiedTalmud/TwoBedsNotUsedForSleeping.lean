import VerifiedTalmud.Catalog
/-! 56b:1. Within the three uses compared here both special designations exclude sleeping. The comparison gives them the same exemption. The model leaves an ordinary sleeping bed subject to overturning. Storage here means exclusive designation for vessels. -/
namespace Talmud.TwoBedsNotUsedForSleeping
open Catalog

def words : List String := ["מידי", "דהוה", "אמטה", "המיוחדת", "לכלים", "דתניא", "אם", "היתה", "מטה", "המיוחדת", "לכלים", "אין", "צריך", "לכפותה"]

abbrev overturn753 (storage fortune : Bool) := !(storage || fortune)

theorem textualCase  :
    ((words.drop 0).take 5 = ["מידי", "דהוה", "אמטה", "המיוחדת", "לכלים"]) ∧
    (overturn753 true false = overturn753 false true ∧ overturn753 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s f : Bool) :
    ((words.drop 6).take 8 = ["אם", "היתה", "מטה", "המיוחדת", "לכלים", "אין", "צריך", "לכפותה"]) ∧
    (overturn753 s f = true ↔ s = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.TwoBedsNotUsedForSleeping
