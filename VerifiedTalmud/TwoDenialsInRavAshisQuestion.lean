import VerifiedTalmud.Catalog
/-! 27a:18. Fix the availability of a hiding place. Compare requiring a claim of hiding with accepting a denial of violation alone. Consider only these two hypothetical tests. The fragment leaves Rav Ashi’s dilemma open. -/
namespace Talmud.TwoDenialsInRavAshisQuestion
open Catalog

def words : List String := ["בעי", "רב", "אשי", "אמרה", "לא", "נחבאתי", "ולא", "נטמאתי", "מהו", "מי", "אמרינן"]

abbrev testimony (hid harmed : Bool) := hid = false ∧ harmed = false
abbrev accepts (requiresHiding hid harmed : Bool) := harmed = false ∧ (requiresHiding = true → hid = true)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["בעי", "רב", "אשי"]) else
  false

theorem textualCase (h v : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 5 = ["אמרה", "לא", "נחבאתי", "ולא", "נטמאתי"]) ∧
    ((accepts false h v ∧ ¬ accepts true h v) ↔ testimony h v) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 8).take 3 = ["מהו", "מי", "אמרינן"]) ∧
    (accepts true true v ↔ accepts false true v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TwoDenialsInRavAshisQuestion
