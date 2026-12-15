import VerifiedTalmud.Catalog
/-! 9b:1. Read the preceding opening clause as exempting the anointed priest only for sanctuary impurity and the closing clause as exempting him throughout. The shared exemption is independent of the subsequent resolution by levels of poverty. -/
namespace Talmud.TheConflictOverTheAnointedPriestsLiability
open Catalog

def words : List String := ["קשיין", "אהדדי"]

inductive Case58 where | testimony | utterance | sanctuary deriving DecidableEq
open Case58
abbrev opening58 (c : Case58) := c ≠ sanctuary
abbrev closing58 (_c : Case58) : Prop := False

theorem textualCase (c : Case58) :
    ((words.drop 0).take 2 = ["קשיין", "אהדדי"]) ∧
    ((opening58 c ∧ ¬ closing58 c) ↔ c = testimony ∨ c = utterance) := by
  refine ⟨by decide, ?_⟩
  cases c <;> simp [opening58, closing58]

theorem consequence (c : Case58) :
    ((words.drop 0).take 2 = ["קשיין", "אהדדי"]) ∧
    ((opening58 c ↔ closing58 c) ↔ c = sanctuary) := by
  refine ⟨by decide, ?_⟩
  cases c <;> simp [opening58, closing58]

end Talmud.TheConflictOverTheAnointedPriestsLiability
