import VerifiedTalmud.Catalog
/-! 12a:6. Use two categories of event and day. The explicit clause pairs a favorable occurrence with an auspicious day. The Hebrew abbreviates the continuation. The supplied English gives the adverse parallel as well. Simultaneously reversing both categories preserves the correspondence. -/
namespace Talmud.YoseAndTheCharacterOfTheDay
open Catalog

def words : List String := ["גופא", "ר'", "יוסי", "אומר", "מגלגלין", "זכות", "ליום", "זכאי", "וכו'"]

abbrev match453 (fortunate auspicious : Bool) := fortunate == auspicious

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 1 = ["יוסי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 8 = ["גופא", "ר'", "יוסי", "אומר", "מגלגלין", "זכות", "ליום", "זכאי"]) ∧
    (match453 true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (e d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 1 = ["וכו'"]) ∧
    (match453 false d = !d ∧ match453 (!e) (!d) = match453 e d) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> decide

end Talmud.YoseAndTheCharacterOfTheDay
