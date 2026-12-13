import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 103a:9. Ameimar answers Rav Ashi by distinguishing a support’s owner from its actual wearer.
MODEL: A qualifying use of the supports can be by an eligible owner or by an eligible recipient after transfer. In Ameimar’s case the owner cannot qualify. This separates the device’s fitness from the person’s.
-/
namespace Talmud.SupportTransferAnswer
open Catalog

def test (v w : Person) (o t r : Prop) := v=«amemar» ∧ w=«rav-ashi» ∧ ((¬t ∧ o) ∨ (t ∧ r))

theorem criterion (t r : Prop) :
    test «amemar» «rav-ashi» False t r ↔ t ∧ r := by
  simp [test,«amemar»,«rav-ashi»] at * <;> grind

theorem boundary (r o : Prop) :
    (test «amemar» «rav-ashi» o True r ∨ test «amemar» «rav-ashi» o False r) ∧ ¬o ↔ r ∧ ¬o := by
  simp [test,«amemar»,«rav-ashi»] at * <;> grind

end Talmud.SupportTransferAnswer
