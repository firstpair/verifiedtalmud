import VerifiedTalmud.Catalog

namespace Talmud.BridalEntryProof
open Catalog
set_option autoImplicit false

def evidence (p : Person) (e w c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (e ∧ w ∧ (w → ¬c))

theorem separate (e w c : Prop) (x : evidence «rabbi-yochanan-b-napacha» e w c) : ¬c ∧ ¬evidence «rabbi-yochanan-b-napacha» e w True ∧ ¬evidence «rabbi-yochanan-b-napacha» e False c := by
  unfold evidence at *
  grind

theorem testimony (e w : Prop) : (¬evidence «rabbi-yochanan-b-napacha» e w False ∧ ¬evidence «rabbi-yochanan-b-napacha» e w True) ↔ ¬e ∨ ¬w := by
  unfold evidence at *
  grind

end Talmud.BridalEntryProof
