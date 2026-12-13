import VerifiedTalmud.Catalog

namespace Talmud.SackBurden
open Catalog

/- SOURCE: Avodah Zarah 23a:6.
MODELING: Rav’s distinction concerns disqualification from a load. Contrast the calf with the other case, holding unrelated work absent. -/

def sackBurden (p : Person) (calf : Prop) (load : Prop) (drew : Prop) := p=rav ∧ (load ∧ (¬calf ∨ drew))

theorem criterion (load : Prop) (drew : Prop) : sackBurden rav False load drew ∧ ¬sackBurden rav True load drew ↔ load ∧ ¬drew := by
  unfold sackBurden at *
  grind

theorem consequence (calf : Prop) (load : Prop) : sackBurden rav calf load True ∧ ¬sackBurden rav calf load False ↔ calf ∧ load := by
  unfold sackBurden at *
  grind

end Talmud.SackBurden
