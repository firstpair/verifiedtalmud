import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 62a:8-11. Rav Ḥisda requires a full rental while Rav Sheshet allows a symbolic one.
MODEL: Use the document-and-guarantee explanation, not the rejected peruta distinction. Assume a rental was made.
-/
namespace Talmud.RentalEvidence
open Catalog

def test (v : Person) (document guarantee : Prop) := v=«rav-sheshet» ∨ (document ∧ guarantee)

theorem split (d g : Prop) :
    (test «rav-sheshet» d g ∧ ¬test «rav-chisda» d g) ↔ ¬d ∨ ¬g := by
  simp [test,«rav-chisda»,«rav-sheshet»] at * <;> grind

theorem repair (d g : Prop) :
    (test «rav-chisda» True g ∧ ¬test «rav-chisda» d g) ↔ g ∧ ¬d := by
  simp [test,«rav-chisda»,«rav-sheshet»]; grind

end Talmud.RentalEvidence
