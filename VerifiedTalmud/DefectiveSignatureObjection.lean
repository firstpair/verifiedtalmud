import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 170a:4-7. Abaye proposes contrasting delivery witnesses with Meir’s signature rule. The objection invokes a document defective on its face.
MODEL: Treat unsigned and invalidly signed documents separately. Compare qualified delivery with valid signatures after applying the objection.
-/
namespace Talmud.DefectiveSignatureObjection
open Catalog

def test (v : Person) (delivery validSignature intrinsicDefect : Prop) := ¬intrinsicDefect ∧ (v=«abaye» ∧ delivery ∨ v=«rabbi-meir» ∧ validSignature)

theorem criterion (d s f : Prop) :
    test «abaye» d s f ∧ ¬test «rabbi-meir» d s f ↔ d ∧ ¬s ∧ ¬f := by
  simp [test,«abaye»,«rabbi-meir»] at * <;> grind

theorem boundary (d s f : Prop) :
    (test «abaye» d s f ↔ test «rabbi-meir» d s f) ↔ f ∨ (d ↔ s) := by
  simp [test,«abaye»,«rabbi-meir»] at * <;> grind

end Talmud.DefectiveSignatureObjection
