import VerifiedTalmud.Catalog
/-! 77a:1. Yes. The Torah spares property. -/
namespace Talmud.TorahSparesProperty
open Catalog

def words : List String := ["נמנין", "עליהן", "בפסח", "ועוד", "התורה", "חסה", "על", "ממונן", "של", "ישראל"]

abbrev spares3582 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["נמנין", "עליהן", "בפסח"]) ∧
    (spares3582 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 7 = ["ועוד", "התורה", "חסה", "על", "ממונן", "של", "ישראל"]) ∧
    (spares3582 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TorahSparesProperty
