import VerifiedTalmud.Catalog
/-! 114b:1. True denotes presumed despair of recovery in the aligned interpretation. Compare the two cases only on this question. A shared negative assessment also satisfies the bare equation. This separates the comparison from Rabbi Shimon’s particular premise. -/
namespace Talmud.DespairAfterTheftAndRobbery
open Catalog

def words : List String := ["וקיימא", "לן", "כגזלן", "לר\"ש:"]

abbrev assimilated (theft robbery : Bool) := theft = robbery

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 1 = ["לר\"ש:"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["וקיימא", "לן", "כגזלן", "לר\"ש:"]) ∧
    (assimilated t true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 2 = ["כגזלן", "לר\"ש:"]) ∧
    (assimilated false false ∧ ¬ assimilated false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DespairAfterTheftAndRobbery
