import VerifiedTalmud.Catalog

namespace Talmud.ReleaseSequence
open Catalog
set_option autoImplicit false

def paired (p : Person) (h m g : Prop) := p=«rabbi-shimon-b-lakish» ∧ (¬(h ∧ m) ∧ (g → ¬m))

theorem pairing (m : Prop) : paired «rabbi-shimon-b-lakish» True m True ↔ ¬m := by
  unfold paired at *
  grind

theorem distinction : paired «rabbi-shimon-b-lakish» True False True ∧ ¬paired «rabbi-shimon-b-lakish» True True False := by
  unfold paired at *
  grind

end Talmud.ReleaseSequence
