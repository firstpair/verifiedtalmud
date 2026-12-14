import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 57a:11-12. Rav Pappa asks whether intervening exit can still disqualify an already leavened offering.
MODEL: Model a qualifying second act under two readings of the effect of exit. Leave the question unresolved.
-/
namespace Talmud.LeaveningExitInteraction
open Catalog

def test (v : Person) (x a q : Prop) := v=«rav-pappa» ∧ (q ∧ ¬(x ∧ a))

theorem criterion (x q : Prop) :
    test «rav-pappa» x False q ∧ ¬test «rav-pappa» x True q ↔ x ∧ q := by
  simp [test] at * <;> grind

theorem boundary (x a : Prop) :
    (test «rav-pappa» x a False ↔ test «rav-pappa» x a True) ↔ x ∧ a := by
  simp [test] at * <;> grind

end Talmud.LeaveningExitInteraction
