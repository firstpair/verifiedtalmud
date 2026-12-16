import VerifiedTalmud.Catalog
/-! 25b:15. The speaker formula introduces the baraita on 26a. The first five entries concern deaths of parents, a teacher and two communal leaders. Counting the two parents separately, the continuation adds three calamities and three sights of destruction to the five deaths. -/
namespace Talmud.OpeningTheListOfPermanentRents
open Catalog

def words : List String := ["ת\"ר"]

abbrev personal740 := ["father","mother","Torah teacher","Nasi","head of court"]
abbrev public740 := ["evil news","curse","burned scroll","cities of Judea","Temple","Jerusalem"]

theorem textualCase  :
    ((words.drop 0).take 1 = ["ת\"ר"]) ∧
    (personal740.take 2 = ["father","mother"] ∧ (personal740.drop 2).length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["ת\"ר"]) ∧
    ((personal740 ++ public740).length = 11 ∧ (public740.drop 3) = ["cities of Judea","Temple","Jerusalem"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OpeningTheListOfPermanentRents
