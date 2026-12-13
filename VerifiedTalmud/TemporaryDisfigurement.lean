import VerifiedTalmud.Catalog

namespace Talmud.TemporaryDisfigurement
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 1:1:9.
MODELING: Compare the two reconstructions of the debate over Yehuda’s view. Removed denotes removal during the festival. The named temporary-harm premise treats interim disfigurement as a bar even then. -/

def first (removed : Prop) (debated : Prop) (barred : Prop) := (debated ↔ removed) ∧ (¬removed → barred)

def second (removed : Prop) (debated : Prop) (barred : Prop) := (debated ↔ ¬removed) ∧ (removed → ¬barred)

def temporary (p : Person) (removed : Prop) (barred : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (removed → barred)

theorem excludingOneReading (removed : Prop) (debated : Prop) (barred : Prop) : temporary «rabbi-yehudah-b-ilai» removed barred → removed → first removed debated barred ∨ second removed debated barred → debated ∧ barred ∧ ¬second removed debated barred := by
  unfold first second temporary at *
  grind

theorem laterRemoval (removed : Prop) (debated : Prop) (barred : Prop) : ¬removed → (first removed debated barred ↔ ¬debated ∧ barred) ∧ temporary «rabbi-yehudah-b-ilai» removed False := by
  unfold first temporary at *
  grind

end Talmud.TemporaryDisfigurement
