import VerifiedTalmud.Catalog

namespace Talmud.BreachDomains
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 9:3:1.
MODELING: Record only express liability and exemption for transfers involving a breached courtyard. The two clauses address different opposite domains. Leave the remaining combinations unanswered. -/

def answers (p : Option Person) (privateSide liable : Prop) :=
  (p=some Person.eliezer ∧ privateSide ∧ liable) ∨
  (p=none ∧ ¬privateSide ∧ ¬liable)

theorem noConflict (a x y : Prop) : ¬(answers (some Person.eliezer) a x ∧ answers none a y) := by
  unfold answers at *
  grind

theorem table (a x : Prop) : (answers (some Person.eliezer) a x ∨ answers none a x) ↔ (a ↔ x) := by
  unfold answers at *
  grind

end Talmud.BreachDomains
