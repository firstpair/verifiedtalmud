import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 117a:1-4. A changed ruling about smaller losses is offered as a rival explanation for later expansion.
MODEL: Contrast a general prohibition on extrapolating fines with an earlier restriction to large losses.
-/
namespace Talmud.FineExtensionRival
open Catalog

def test (f l : Prop) := ¬f ∧ l

theorem criterion (f l : Prop) :
    ¬test f l ∧ test f True ↔ ¬f ∧ ¬l := by
  simp [test] at * <;> grind

theorem boundary (f l : Prop) :
    ¬test f l ∧ ¬test f (¬l) ↔ f := by
  simp [test] at * <;> grind

end Talmud.FineExtensionRival
