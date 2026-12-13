import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 18a:17. With one unwitting and one deliberate act Rabbi differs over the second-only mistake. Both deliberate acts are exempt.
MODEL: Restrict to at most one unwitting act by the same person. Do not apply the later two-person precaution here.
-/
namespace Talmud.OrderedPiecesAwareness
open Catalog

def test (v : Person) (firstView first second : Prop) := v=«rabi» ∧ ¬(first ∧ second) ∧ (first ∨ ¬firstView ∧ second)

theorem criterion (a b : Prop) :
    test «rabi» False a b ∧ ¬test «rabi» True a b ↔ ¬a ∧ b := by
  simp [test] at * <;> grind

theorem boundary (a b : Prop) :
    test «rabi» False a b ∧ (test «rabi» True a b ↔ ¬test «rabi» True b a) ↔ (a ↔ ¬b) := by
  simp [test] at * <;> grind

end Talmud.OrderedPiecesAwareness
