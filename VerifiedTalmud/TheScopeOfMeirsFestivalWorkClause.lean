import VerifiedTalmud.Catalog
/-! 55a:16. The invitation to hear evidence precedes the named report of Meir. The relative clause restricts the work to a festival purpose. The fragment ends with the purpose clause before the ruling. -/
namespace Talmud.TheScopeOfMeirsFestivalWorkClause
open Catalog

def words : List String := ["תא", "שמע", "רבי", "מאיר", "אומר", "כל", "מלאכה", "שהיא", "לצורך", "המועד"]

abbrev scope119 := words.drop 5

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 5 = ["תא", "שמע", "רבי", "מאיר", "אומר"]) ∧
    (words.take 2 = ["תא","שמע"] ∧ words[4]? = some "אומר") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 5 = ["כל", "מלאכה", "שהיא", "לצורך", "המועד"]) ∧
    (scope119.take 2 = ["כל","מלאכה"] ∧ scope119.drop 2 = ["שהיא","לצורך","המועד"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheScopeOfMeirsFestivalWorkClause
