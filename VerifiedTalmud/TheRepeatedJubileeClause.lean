import VerifiedTalmud.Catalog
/-! 15b:14. The question asks how Rabbi uses the verse. Compare its three-word clause with the closing quotation. Use the aligned explanation about the foreign master. Model release by this route alone, excluding anyone previously redeemed. -/
namespace Talmud.TheRepeatedJubileeClause
open Catalog

def words : List String := ["ורבי", "האי", "(ויקרא", "כה,", "נד)", "ויצא", "בשנת", "היובל", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לכדתניא", "ויצא", "בשנת", "היובל"]

abbrev authority := «rabi»
abbrev citation := (words.drop 5).take 3
abbrev atJubilee (redeemed jubilee : Bool) := !redeemed && jubilee

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 1 = ["ורבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 2 = ["ורבי", "האי"] ∧
     (words.drop 5).take 3 = ["ויצא", "בשנת", "היובל"] ∧
     (words.drop 11).take 6 = ["מיבעי", "ליה", "לכדתניא", "ויצא", "בשנת", "היובל"]) ∧
    (authority = «rabi» ∧ citation = ["ויצא","בשנת","היובל"] ∧ words.drop 14 = citation) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 14).take 3 = ["ויצא", "בשנת", "היובל"]) ∧
    (atJubilee r true ≠ atJubilee r false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheRepeatedJubileeClause
