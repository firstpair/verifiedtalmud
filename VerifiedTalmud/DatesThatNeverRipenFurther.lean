import VerifiedTalmud.Catalog
/-! 28b:8. For the palms specified in the reply the present stage is the final stage. This tests the developmental distinction alone. An unripe stage is transitional precisely when further ripening is expected. -/
namespace Talmud.DatesThatNeverRipenFurther
open Catalog

def words : List String := ["התם", "בדניסחני"]

abbrev mature414 (willRipen ripe : Bool) := ripe || !willRipen

theorem textualCase  :
    ((words.drop 0).take 2 = ["התם", "בדניסחני"]) ∧
    (mature414 false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    ((words.drop 0).take 2 = ["התם", "בדניסחני"]) ∧
    (mature414 w false = false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.DatesThatNeverRipenFurther
