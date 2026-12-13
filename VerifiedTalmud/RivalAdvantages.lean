import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 26b:3-5. Abaye’s unresolved comparison weighs breadth across offerings against tithe’s ability to sanctify adjacent numbers.
MODEL: Treat the two cited advantages as independent criteria. Do not supply a ruling or assume equal importance.
-/
namespace Talmud.RivalAdvantages
open Catalog

def test (v : Person) (breadth adjacent : Prop) := v=«abaye» ∧ breadth ∧ ¬adjacent

theorem trade (b a : Prop) :
    (¬test «abaye» b a ∧ ¬test «abaye» a b) ↔ (b ↔ a) := by
  simp [test] at * <;> grind

theorem loss (b a : Prop) (h : test «abaye» b a) :
    ¬test «abaye» a b ∧ ¬test «abaye» b True := by
  simp [test] at * <;> grind

end Talmud.RivalAdvantages
