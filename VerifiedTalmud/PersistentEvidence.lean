import VerifiedTalmud.Catalog

namespace Talmud.PersistentEvidence
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 10:7:6.
MODELING: Within the stated interval compare Yose son of Yehuda's attribution of evidentiary value to early signs with Yose bar Hanina's persistence qualification. Assume no other evidence. -/

def early (p : Person) (recorded : Prop) (accepted : Prop) := p=«rabbi-yose-b-yehudah» ∧ (accepted ↔ recorded)

def qualified (p : Person) (recorded : Prop) (persists : Prop) (accepted : Prop) := p=«rabbi-yose-b-chanina» ∧ (accepted ↔ recorded ∧ persists)

theorem differenceInClassification (recorded : Prop) (persists : Prop) (accepted : Prop) : ¬(early «rabbi-yose-b-yehudah» recorded accepted ↔ qualified «rabbi-yose-b-chanina» recorded persists accepted) ↔ recorded ∧ ¬persists := by
  unfold early qualified at *
  grind

theorem negativeEvidence (recorded : Prop) (persists : Prop) (accepted : Prop) : recorded → qualified «rabbi-yose-b-chanina» recorded persists accepted → (¬accepted ↔ ¬persists) := by
  unfold qualified at *
  grind

end Talmud.PersistentEvidence
