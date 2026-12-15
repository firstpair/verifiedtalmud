import VerifiedTalmud.Catalog
/-! 71a:16. The first liquid is wine and the second is wine or oil. Two lots of wine can mix even if held separately. Wine and oil are unsuitable for mixing here. Holding the vessels separate in both cases still gives different results. -/
namespace Talmud.AbayeOnWineInSeparateVessels
open Catalog

def words : List String := ["א\"ל", "אביי", "יין", "ויין", "ראוי", "לערב", "יין", "ושמן", "אין", "ראוי", "לערב:"]

abbrev canCombine (secondIsWine : Bool) (_separate : Bool) := secondIsWine

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 4 = ["יין", "ויין", "ראוי", "לערב"]) ∧
    (canCombine true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 5 = ["יין", "ושמן", "אין", "ראוי", "לערב:"]) ∧
    (canCombine false s = false ∧ canCombine true true ≠ canCombine false true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AbayeOnWineInSeparateVessels
