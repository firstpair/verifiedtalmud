import VerifiedTalmud.Catalog

namespace Talmud.MemoryRecord
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 5:4:3.
MODELING: Model La’s explanation for written arguments. Assume the record is accurate and compare whether the disputed recollection differs from the original statement. -/

def corrects (p : Person) (said remembered : Prop) := p=«rabbi-ila-jerusalem» ∧ ¬(said ↔ remembered)

theorem one (s a : Prop) : corrects «rabbi-ila-jerusalem» s a ↔ ¬corrects «rabbi-ila-jerusalem» s (¬a) := by
  unfold corrects at *
  grind

theorem recover (s t a : Prop) (h : corrects «rabbi-ila-jerusalem» s a) (k : corrects «rabbi-ila-jerusalem» t a) : s ↔ t := by
  unfold corrects at *
  grind

end Talmud.MemoryRecord
