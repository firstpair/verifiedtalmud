import VerifiedTalmud.Catalog
/-! 23b:6. The list follows the three clauses in order. True marks witnesses present. The middle clause is the sole exception. After the three-word attribution and assent the answer repeats the seven words of the question verbatim. -/
namespace Talmud.AbayesWitnessPattern
open Catalog

def words : List String := ["רישא", "וסיפא", "דאיכא", "עדים", "מציעתא", "דליכא", "עדים", "אמר", "אביי", "אין", "רישא", "וסיפא", "דאיכא", "עדים", "מציעתא", "דליכא", "עדים"]

abbrev witnesses := [true,false,true]

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 7).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 7 = ["רישא", "וסיפא", "דאיכא", "עדים", "מציעתא", "דליכא", "עדים"]) ∧
    (witnesses.head? = witnesses.getLast? ∧ witnesses[1]? = some false ∧ witnesses.count true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 10 = ["אמר", "אביי", "אין", "רישא", "וסיפא", "דאיכא", "עדים", "מציעתא", "דליכא", "עדים"]) ∧
    (words.take 7 = words.drop 10 ∧ words[9]? = some "אין") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayesWitnessPattern
