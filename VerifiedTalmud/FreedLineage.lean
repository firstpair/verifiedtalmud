import VerifiedTalmud.Catalog

namespace Talmud.FreedLineage
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 3:13:1.
MODELING: For this child assume emancipation removes slave status alone. Compare Tarfon’s proposed escape from inherited status with Eliezer’s double classification. -/

def unencumbered (p : Person) (freed : Prop) := freed ∧ p≠Person.eliezer
def restricted (p : Person) (freed : Prop) := ¬freed ∨ p=Person.eliezer

theorem disagreement (f : Prop) : unencumbered «rabbi-tarfon» f ∧ restricted Person.eliezer f ↔ f := by
  have ne : «rabbi-tarfon» ≠ Person.eliezer := by decide
  unfold unencumbered restricted; grind

theorem agreement (f : Prop) : (unencumbered «rabbi-tarfon» f ↔ unencumbered Person.eliezer f) ↔ ¬f := by
  have ne : «rabbi-tarfon» ≠ Person.eliezer := by decide
  unfold unencumbered; grind

end Talmud.FreedLineage
