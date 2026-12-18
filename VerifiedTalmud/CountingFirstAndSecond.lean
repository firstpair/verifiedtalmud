import VerifiedTalmud.Catalog
/-! 74b:16. Degrees of impurity. Counting first and second. -/
namespace Talmud.CountingFirstAndSecond
open Catalog

def words : List String := ["איבעיא", "להו", "מהו", "למנות", "בו", "ראשון", "ושני"]

abbrev degrees3079 : List String := ["first","second"]

theorem textualCase  :
    ((words.drop 0).take 2 = ["איבעיא", "להו"]) ∧
    (degrees3079.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 5 = ["מהו", "למנות", "בו", "ראשון", "ושני"]) ∧
    (degrees3079 = ["first","second"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CountingFirstAndSecond
