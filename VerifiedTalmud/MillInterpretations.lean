import VerifiedTalmud.Catalog

namespace Talmud.MillInterpretations
open Catalog

/- SOURCE: Moed Katan 10a:11–12.
MODELING: Compare the two interpretations of Rabbi Yehuda's restriction on initial work. Rav Yehuda reads the term as grooving. -/

def first (p : Person) (newWork : Prop) (grooves : Prop) := p=«rav-yehudah-b-yechezkel» ∧ newWork ∧ grooves

def second (newWork : Prop) (opening : Prop) := newWork ∧ opening

theorem whenReadingsDiffer (newWork : Prop) (grooves : Prop) (opening : Prop) : ¬(first «rav-yehudah-b-yechezkel» newWork grooves ↔ second newWork opening) ↔ newWork ∧ ¬(grooves ↔ opening) := by
  unfold first second at *
  grind

theorem jointRestriction (newWork : Prop) (grooves : Prop) (opening : Prop) : first «rav-yehudah-b-yechezkel» newWork grooves ∧ second newWork opening ↔ newWork ∧ grooves ∧ opening := by
  unfold first second at *
  grind

end Talmud.MillInterpretations
