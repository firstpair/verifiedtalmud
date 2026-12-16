import VerifiedTalmud.Catalog
/-! 63a:1. Rava’s sentence begins on 62b. The object of the verb is the mishna. The final expression means in accordance with him. The antecedent on 62b is Rabbi Oshaya. -/
namespace Talmud.ResolutionFollowingOshaya
open Catalog

def words : List String := ["דמתרצנא", "מתני'", "כוותיה"]

abbrev object513 := (words.drop 1).take 1
abbrev standard513 := words.drop 2

theorem textualCase  :
    ((words.drop 0).take 2 = ["דמתרצנא", "מתני'"]) ∧
    (object513 = ["מתני'"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["כוותיה"]) ∧
    (standard513 = ["כוותיה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ResolutionFollowingOshaya
