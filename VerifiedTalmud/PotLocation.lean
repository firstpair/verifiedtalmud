import VerifiedTalmud.Catalog

namespace Talmud.PotLocation
open Catalog

/- SOURCE: Nazir 45b:3–4.
MODELING: Meir excludes the impure case outside the sanctuary. Compare the first reading requiring both purity and the sanctuary for this practice. -/

def included (p : Person) (pure : Prop) (inside : Prop) := p=«rabbi-meir» ∧ (pure ∨ inside)

theorem criterion (pure : Prop) (inside : Prop) : included «rabbi-meir» pure inside ∧ ¬(pure ∧ inside) ↔ ¬(pure ↔ inside) := by
  unfold included at *
  grind

theorem consequence (pure : Prop) (inside : Prop) : included «rabbi-meir» pure True ∧ ¬included «rabbi-meir» pure inside ↔ ¬pure ∧ ¬inside := by
  unfold included at *
  grind

end Talmud.PotLocation
