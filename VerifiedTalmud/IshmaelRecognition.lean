import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 56b:19. The dream interpretation requires Ishmael son of Abraham rather than a generic traveler.
MODEL: Treat this as a literary identification condition only. Contrast with one based on broad resemblance without genealogical identification.
-/
namespace Talmud.IshmaelRecognition
open Catalog

def test (v : Person) (parent : Person) (strict resemblance identified : Prop) := v=«ishmael» ∧ parent=«abraham» ∧ resemblance ∧ (strict → identified)

theorem criterion (r i : Prop) :
    test «ishmael» «abraham» False r i ∧ ¬test «ishmael» «abraham» True r i ↔ r ∧ ¬i := by
  simp [test,«ishmael»,«abraham»] at * <;> grind

theorem boundary (r i : Prop) :
    (test «ishmael» «abraham» True r i ↔ test «ishmael» «abraham» False r i) ↔ (r → i) := by
  simp [test,«ishmael»,«abraham»] at * <;> grind

end Talmud.IshmaelRecognition
