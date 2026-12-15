import VerifiedTalmud.Catalog
/-! 52b:10. In the Rabbis’ reply an independent scriptural source defeats the inference of borrowing. Model only that attribution question. Restrict the test to the two candidate sources. No historical claim about either group is assumed. -/
namespace Talmud.IndependentSourceDespiteParallelCustom
open Catalog

def words : List String := ["ורבנן", "כיון", "דכתיב", "סייף", "באורייתא", "לא", "מינייהו", "קא", "גמרינן"]

abbrev borrowed (scriptural parallelCustom : Bool) := !scriptural && parallelCustom

theorem textualCase (p : Bool) :
    ((words.drop 1).take 4 = ["כיון", "דכתיב", "סייף", "באורייתא"]) ∧
    (borrowed true p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    ((words.drop 5).take 4 = ["לא", "מינייהו", "קא", "גמרינן"]) ∧
    (borrowed s true = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.IndependentSourceDespiteParallelCustom
