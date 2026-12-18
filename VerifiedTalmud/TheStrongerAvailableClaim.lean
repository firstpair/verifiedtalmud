import VerifiedTalmud.Catalog
/-! 27b:1. Rav Ashi’s question starts at 27a:18. Test only support from the unused stronger claim of hiding. The distinction about contrary proof comes from 27b:3–4. Distinguish rejecting the rule from encountering established contrary evidence. Absence of this support does not prove the woman’s statement false. -/
namespace Talmud.TheStrongerAvailableClaim
open Catalog

def words : List String := ["מה", "לי", "לשקר", "או", "דלמא", "לא", "אמרינן"]

def context27ap18 : List String := ["בעי", "רב", "אשי", "אמרה", "לא", "נחבאתי", "ולא", "נטמאתי", "מהו", "מי", "אמרינן"]
abbrev supports2142 (stronger contradicted applyRule : Bool) := stronger && !contradicted && applyRule
def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context27ap18.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (s c : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 7 = ["מה", "לי", "לשקר", "או", "דלמא", "לא", "אמרינן"]) ∧
    (supports2142 s c true ≠ supports2142 s c false ↔ s = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem consequence (c a : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 7 = ["מה", "לי", "לשקר", "או", "דלמא", "לא", "אמרינן"]) ∧
    (supports2142 true c a = false ↔ c = true ∨ a = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.TheStrongerAvailableClaim
