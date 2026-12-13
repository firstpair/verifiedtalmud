import VerifiedTalmud.Catalog

namespace Talmud.SmallLampProof
open Catalog
set_option autoImplicit false

def novel (p : Person) (m a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (m ∨ a)

theorem merchandise (m a : Prop) : (novel «rabbi-yochanan-b-napacha» m a ∧ ¬ novel «rabbi-yochanan-b-napacha» False a) ↔ m ∧ ¬a := by
  unfold novel at *
  grind

theorem unresolved (m a : Prop) (h : novel «rabbi-yochanan-b-napacha» m a) : (¬m → a) ∧ (¬a → m) ∧ novel «rabbi-yochanan-b-napacha» a m := by
  unfold novel at *
  grind

end Talmud.SmallLampProof
