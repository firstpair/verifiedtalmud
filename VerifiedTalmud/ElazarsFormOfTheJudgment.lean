import VerifiedTalmud.Catalog
/-! 30a:18. Model the concerns in the aligned commentary as avoiding implied unanimity and disclosure of individual votes. Extract the final three words. They attribute exemption to the deliberation without identifying individual judges. -/
namespace Talmud.ElazarsFormOfTheJudgment
open Catalog

def words : List String := ["ור'", "אלעזר", "אית", "ליה", "דמר", "ואית", "ליה", "דמר", "הלכך", "כתבי", "הכי", "מדבריהם", "נזדכה", "פלוני:"]

abbrev acceptable (impliesConsensus namesVotes : Bool) := !impliesConsensus && !namesVotes
abbrev formula := words.drop 11

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 2 = ["ור'", "אלעזר"]) else
  false

theorem textualCase (c v : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 8 = ["ור'", "אלעזר", "אית", "ליה", "דמר", "ואית", "ליה", "דמר"]) ∧
    (acceptable c v = true ↔ c = false ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases v <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 8).take 6 = ["הלכך", "כתבי", "הכי", "מדבריהם", "נזדכה", "פלוני:"]) ∧
    (formula = ["מדבריהם","נזדכה","פלוני:"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElazarsFormOfTheJudgment
