import VerifiedTalmud.Catalog
/-! 14b:11. Use value and portability as the two marks of cash equivalence in the aligned explanation. The phrase selects the valuable but immovable case. The three earlier examples are treated as portable. Even granting value, the reading leaves them outside the selected class. -/
namespace Talmud.AshisDistinctionBetweenMoneyAndWorth
open Catalog

def words : List String := ["אלא", "אמר", "רב", "אשי", "שוה", "כסף", "ולא", "כסף", "והני", "כולהו", "כסף", "נינהו"]

abbrev money1289 (valuable portable : Bool) := valuable && portable
abbrev worth1289 (valuable portable : Bool) := valuable = true ∧ money1289 valuable portable = false

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 1 = ["אשי"]) else
  false

theorem textualCase (v p : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 4).take 4 = ["שוה", "כסף", "ולא", "כסף"]) ∧
    (worth1289 v p ↔ v = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases p <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 8).take 4 = ["והני", "כולהו", "כסף", "נינהו"]) ∧
    (¬ worth1289 v true ∧ money1289 true true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.AshisDistinctionBetweenMoneyAndWorth
