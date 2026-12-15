import VerifiedTalmud.Catalog
/-! 29b:18. The opening assigns the instruction to Abaye and introduces it with at all times. The wording about the community follows on 30a. Use Berakhot 30a:1 as context. True stands for oneself and false for others. This side gives only the speaker and scope. -/
namespace Talmud.AbayesOpeningForTheTravelersPrayer
open Catalog

def words : List String := ["אמר", "אביי", "לעולם"]

abbrev teacher := «abaye»
abbrev scopeWord := words.drop 2
abbrev includesSelf (plural : Bool) := if plural then [true,false] else [true]

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 3 = ["אמר", "אביי", "לעולם"]) ∧
    (teacher = «abaye» ∧ scopeWord = ["לעולם"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 2 = ["אביי", "לעולם"]) ∧
    (true ∈ includesSelf p ∧ (false ∈ includesSelf p ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AbayesOpeningForTheTravelersPrayer
