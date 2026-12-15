import VerifiedTalmud.Catalog
/-! 5b:1. The aligned explanation challenges treating both parallel teachings as imprecise. The short name alone leaves the catalog namesakes unresolved. At least one precise formulation is needed. The argument alone need not select which one. -/
namespace Talmud.TheTwoImpreciseTeachingsObjection
open Catalog

def words : List String := ["ה\"נ", "לאו", "דוקא", "אמר", "רב", "אסי", "אם", "כן", "למה", "לי", "למיתני", "תרתי"]

abbrev objection (firstExact secondExact : Bool) := !firstExact && !secondExact

theorem textualCase (a b : Bool) :
    ((words.drop 0).take 3 = ["ה\"נ", "לאו", "דוקא"] ∧
     (words.drop 6).take 6 = ["אם", "כן", "למה", "לי", "למיתני", "תרתי"]) ∧
    (objection a b = true ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 8).take 4 = ["למה", "לי", "למיתני", "תרתי"]) ∧
    (objection a b = false ↔ a = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheTwoImpreciseTeachingsObjection
