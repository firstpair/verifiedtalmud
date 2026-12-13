import VerifiedTalmud.Catalog

namespace Talmud.ProduceReturn
open Catalog

/- SOURCE: Eruvin 42a:1–6.
MODELING: Follow the immediate context of permission to eat. Compare the two proposed readings of the first tanna against Nehemiah’s joint requirement of return and inadvertence. Keep the second named authority unassigned because the catalog identities overlap. -/

def permission (p : Option Person) (firstReading home accidental : Prop) :=
  (home ∧ accidental) ∨ (p=none ∧ (accidental ∨ (firstReading ∧ home)))

theorem gap (h a : Prop) : (permission none True h a ∧ ¬permission none False h a) ↔ h ∧ ¬a := by
  unfold permission at *
  grind

theorem common (h a : Prop) : (∀ r : Prop, permission none r h a ∧ ¬permission (some «rabbi-nehemiyah») r h a) ↔ a ∧ ¬h := by
  unfold permission
  constructor
  · intro k; specialize k False; grind
  · grind

end Talmud.ProduceReturn
