import VerifiedTalmud.Catalog
/-! 103a:18. Compare a repair to quarters still standing with the collapse case at 103a:17. The two readings assign opposite results to the standing but repaired house. Both models deny continued rights after collapse and preserve them in intact, unrepaired quarters. Leave Abaye’s dilemma unresolved. -/
namespace Talmud.AbayesUnresolvedRepairCase
open Catalog

def words : List String := ["בעי", "אביי", "שיפצה", "מאי", "תיקו:"]

abbrev stays1357 (treatAsRebuild repaired collapsed : Bool) := !collapsed && !(repaired && treatAsRebuild)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["בעי", "אביי", "שיפצה", "מאי"]) ∧
    (stays1357 true true false ≠ stays1357 false true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 1 = ["תיקו:"]) ∧
    (stays1357 true r c ≠ stays1357 false r c ↔ r = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.AbayesUnresolvedRepairCase
