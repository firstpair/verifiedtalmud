import VerifiedTalmud.Catalog

namespace Talmud.GuardedSheaves
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 6:3:1–2.
MODELING: Yose son of Abun proposes a secured enclosure for the comparison with household goods. Treat the lock as a condition on that explanation, not a general requirement for permission. -/

def guardedSheaves (p : Person) (permission : Prop) (loss : Prop) (locked : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (permission ∧ loss ∧ locked)

theorem criterion (permission : Prop) (loss : Prop) (locked : Prop) : permission ∧ loss ∧ ¬guardedSheaves «rebbi-yose-b-rebbu-abun» permission loss locked ↔ permission ∧ loss ∧ ¬locked := by
  unfold guardedSheaves at *
  grind

theorem consequence : ¬guardedSheaves «rebbi-yose-b-rebbu-abun» False True True ∧ ¬guardedSheaves «rebbi-yose-b-rebbu-abun» False True False := by
  unfold guardedSheaves at *
  grind

end Talmud.GuardedSheaves
