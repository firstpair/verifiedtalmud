import VerifiedTalmud.Catalog

namespace Talmud.CapacityWave
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 6:9:9.
MODELING: Isolate the waving impediment in Rav’s qualified account. Capacity concerns only that act. -/

def qualified (p : Person) (capable : Prop) (waved : Prop) (blocked : Prop) := p=rav ∧ (blocked ↔ capable ∧ ¬waved)

def unqualified (waved : Prop) (blocked : Prop) := blocked ↔ ¬waved

theorem incapacityException (capable : Prop) (waved : Prop) (blocked : Prop) : qualified rav capable waved blocked → (¬unqualified waved blocked ↔ ¬capable ∧ ¬waved) := by
  unfold qualified unqualified at *
  grind

theorem observableOmission (capable : Prop) (waved : Prop) (blocked : Prop) : qualified rav capable waved blocked → ¬waved → (blocked ↔ capable) := by
  unfold qualified at *
  grind

end Talmud.CapacityWave
