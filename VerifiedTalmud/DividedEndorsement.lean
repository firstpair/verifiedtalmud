import VerifiedTalmud.Catalog

namespace Talmud.DividedEndorsement
open Catalog

/- SOURCE: Pesachim 78a:18.
MODELING: Project the proposed reconciliation onto Rabbi Yose's endorsement of Rabbi Eliezer for impurity and Rabbi Yehoshua for loss or burning. Compare grounds before assuming disjoint case descriptions. -/

def first (p : Person) (impure : Prop) := p=Person.eliezer ∧ impure

def second (p : Person) (lost : Prop) (burnt : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (lost ∨ burnt)

theorem separationOfGrounds (impure : Prop) (lost : Prop) (burnt : Prop) : impure ∨ lost ∨ burnt → (¬(first Person.eliezer impure ↔ second «rabbi-yehoshua-b-hananyah» lost burnt) ↔ ¬(impure ∧ (lost ∨ burnt))) := by
  unfold first second at *
  grind

theorem physicalAbsence (impure : Prop) (lost : Prop) (burnt : Prop) : lost ∨ burnt → (second «rabbi-yehoshua-b-hananyah» lost burnt ∧ ¬first Person.eliezer impure ↔ ¬impure) := by
  unfold first second at *
  grind

end Talmud.DividedEndorsement
