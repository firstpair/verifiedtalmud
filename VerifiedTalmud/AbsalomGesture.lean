import VerifiedTalmud.Catalog

namespace Talmud.AbsalomGesture
open Catalog
set_option autoImplicit false

def combined (p : Person) (a b c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (c ↔ a ∧ b)

theorem indeterminacy (a b : Prop) (x : combined «rabbi-yochanan-b-napacha» a b False) : ¬a ∨ ¬b := by
  unfold combined at *
  grind

theorem exchange (a b c : Prop) (x : combined «rabbi-yochanan-b-napacha» a b c) : combined «rabbi-yochanan-b-napacha» b a c ∧ (c → (a ↔ b)) := by
  unfold combined at *
  grind

end Talmud.AbsalomGesture
