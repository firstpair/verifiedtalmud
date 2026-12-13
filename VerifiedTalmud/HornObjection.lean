import VerifiedTalmud.Catalog

namespace Talmud.HornObjection
open Catalog

/- SOURCE: Bava Kamma 5b:2–3.
MODELING: Rava’s pit derivation faces the initial-warning objection for horn. The alternate view removes this objection by treating intent as stronger. -/

def hornObjection (p : Person) (horn : Prop) (stronger : Prop) := p=rava ∧ (¬horn ∨ stronger)

theorem criterion (horn : Prop) : hornObjection rava horn True ∧ ¬hornObjection rava horn False ↔ horn := by
  unfold hornObjection at *
  grind

theorem consequence (horn : Prop) : hornObjection rava horn True ∧ hornObjection rava horn False ↔ ¬horn := by
  unfold hornObjection at *
  grind

end Talmud.HornObjection
