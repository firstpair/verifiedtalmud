import VerifiedTalmud.Catalog
/-! 99a:22. The final word introduces the taught clause. Its content follows on 99b. In the argument continued on 99b, the first clause covers a private domain. Assume the winepress adds a case and limit the candidates to the two considered. -/
namespace Talmud.AbayesAppealToTheWinepressClause
open Catalog

def words : List String := ["אמר", "אביי", "מנא", "אמינא", "לה", "מדקתני"]

inductive Domain where | privateArea | karmelit deriving DecidableEq
abbrev addsCase (d : Domain) := d ≠ .privateArea

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 6 = ["אמר", "אביי", "מנא", "אמינא", "לה", "מדקתני"]) ∧
    (words.getLast? = some "מדקתני" ∧ words.take 2 = ["אמר","אביי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Domain) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 4 = ["מנא", "אמינא", "לה", "מדקתני"]) ∧
    (addsCase d ↔ d = .karmelit) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AbayesAppealToTheWinepressClause
