import VerifiedTalmud.Catalog
/-! 95a:15. The two reports concern bread still on the table and bread already removed. The predicate records disqualification through travel alone. Holding travel fixed, differing verdicts in the proposed reconciliation require different states of arrangement. -/
namespace Talmud.RavinDistinguishesTheTravellingLoaves
open Catalog

def words : List String := ["אלא", "כי", "אתא", "רבין", "אמר", "מר", "אמר", "במסודר", "ומר", "אמר", "במסולק", "ולא", "פליגי"]

abbrev losesStatus (travelling arranged : Bool) := travelling && !arranged

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 3).take 1 = ["רבין"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 5).take 6 = ["מר", "אמר", "במסודר", "ומר", "אמר", "במסולק"]) ∧
    (losesStatus true true = false ∧ losesStatus true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 11).take 2 = ["ולא", "פליגי"]) ∧
    ((losesStatus true a ≠ losesStatus true b) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RavinDistinguishesTheTravellingLoaves
