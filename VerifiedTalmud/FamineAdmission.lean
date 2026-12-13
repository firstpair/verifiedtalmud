import VerifiedTalmud.Catalog

namespace Talmud.FamineAdmission
open Catalog

/- SOURCE: Bava Batra 8a:8–9.
MODELING: Separate formal eligibility in Rabbi’s first announcement from visible evidence of learning. Jonathan son of Amram supplies a hidden qualification. Actual feeding before the revision is a separate act of compassion. -/

def eligible (p : Person) (openToAll declared : Prop) :=
  openToAll ∨ declared ∨ p=«yonatan-b-amram»
def visible (p : Person) (openToAll declared : Prop) :=
  p=rabi ∧ (openToAll ∨ declared)

theorem hidden (o d : Prop) : (eligible «yonatan-b-amram» o d ∧ ¬visible rabi o d) ↔ ¬o ∧ ¬d := by
  unfold eligible visible at *
  grind

theorem uniform (o : Prop) : (∀ p d, eligible p o d ↔ visible rabi o d) ↔ o := by
  unfold eligible visible
  constructor
  · intro h; specialize h «yonatan-b-amram» False; grind
  · grind

end Talmud.FamineAdmission
