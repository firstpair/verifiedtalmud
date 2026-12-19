import VerifiedTalmud.Catalog
/-! 143b:10. Asked. Only this. -/
namespace Talmud.EvenIfLeftOnlyThis
open Catalog

def words : List String := ["איני", "והא", "אמר", "ר'", "חנינא", "אפילו", "לא", "הניח", "להם", "אביהם", "אלא"]

abbrev asked4718 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["איני"]) ∧
    (asked4718 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 6 = ["אפילו", "לא", "הניח", "להם", "אביהם", "אלא"]) ∧
    (asked4718 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvenIfLeftOnlyThis
