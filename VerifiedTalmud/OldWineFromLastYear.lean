import VerifiedTalmud.Catalog
/-! 98a:13. One year old. From last year. -/
namespace Talmud.OldWineFromLastYear
open Catalog

def words : List String := ["ישן", "משל", "אשתקד", "כו':"]

abbrev age3062 : Nat := 1

theorem textualCase  :
    ((words.drop 0).take 1 = ["ישן"]) ∧
    (age3062 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["משל", "אשתקד"]) ∧
    (age3062 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OldWineFromLastYear
