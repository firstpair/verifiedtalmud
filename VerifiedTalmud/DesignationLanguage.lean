import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 43a:16-17. Rav Sheshet argues that the term betrothed can signify designation without legally effective betrothal.
MODEL: Test the semantic objection by assuming either designation or effective betrothal suffices to explain the term.
-/
namespace Talmud.DesignationLanguage
open Catalog

def test (v : Person) (effective designated : Prop) := v=«rav-sheshet» ∧ (effective ∨ designated)

theorem necessary (d : Prop) :
    (∀ e, test «rav-sheshet» e d → e) ↔ ¬d := by
  constructor
  · intro h; have p:=h False; simpa [test] using p
  · intro h e q; unfold test at q; grind

theorem ambiguity (d : Prop) :
    test «rav-sheshet» True d ∧ test «rav-sheshet» False d ↔ d := by
  simp [test] at * <;> grind

end Talmud.DesignationLanguage
