import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 19b:9-12. Ameimar’s Persian document ruling extends a language allowance beyond divorce documents.
MODEL: Hold Jewish signatures fixed and compare the restricted possibility with the extension. Test reading ability, treated writing surface and last-line recapitulation as the three safeguards.
-/
namespace Talmud.PersianDocumentExtension
open Catalog

def test (v : Person) (e d r g l : Prop) := v=«amemar» ∧ ((e ∨ d) ∧ r ∧ g ∧ l)

theorem criterion (d r g l : Prop) :
    test «amemar» True d r g l ∧ ¬test «amemar» False d r g l ↔ ¬d ∧ r ∧ g ∧ l := by
  simp [test] at * <;> grind

theorem boundary (e d g l : Prop) :
    test «amemar» e d True g l ∧ ¬test «amemar» e d False g l ↔ (e ∨ d) ∧ g ∧ l := by
  simp [test] at * <;> grind

end Talmud.PersianDocumentExtension
