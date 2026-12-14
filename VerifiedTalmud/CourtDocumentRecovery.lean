import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 16b:17-18. Rabbi Abbahu narrows return by debtor history while Rava invokes foreclosure and authorization records.
MODEL: Compare the two proposed qualifications of court documents, without assuming a debtor who once denied a debt cannot repay.
-/
namespace Talmud.CourtDocumentRecovery
open Catalog

def test (v : Person) (d f a : Prop) := v=«rabbi-abahu» ∧ d ∨ v=«rava» ∧ (f ∨ a)

theorem criterion (d f a : Prop) :
    test «rabbi-abahu» d f a ∧ ¬test «rava» d f a ↔ d ∧ ¬f ∧ ¬a := by
  simp [test,«rabbi-abahu»,«rava»] at * <;> grind

theorem boundary (d f a : Prop) (h : test «rava» d f a) :
    test «rava» (¬d) f a ∧ ¬(test «rabbi-abahu» d f a ↔ test «rabbi-abahu» (¬d) f a) := by
  simp [test,«rabbi-abahu»,«rava»] at * <;> grind

end Talmud.CourtDocumentRecovery
