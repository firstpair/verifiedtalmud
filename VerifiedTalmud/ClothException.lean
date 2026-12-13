import VerifiedTalmud.Catalog

namespace Talmud.ClothException
open Catalog
set_option autoImplicit false

def barrier (p : Person) (v s : Prop) (w h : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (v ∨ s ∨ (3≤w ∧ 3≤h))

theorem smaller (v s : Prop) (w h : Nat) (a : w<3 ∨ h<3) : (barrier «rabbi-yochanan-b-napacha» v s w h ∧ ¬v) ↔ s ∧ ¬v := by
  unfold barrier at *
  grind

theorem relocation (s : Prop) (w h : Nat) : (barrier «rabbi-yochanan-b-napacha» True s w h ∧ ¬barrier «rabbi-yochanan-b-napacha» False s w h) ↔ ¬s ∧ (w<3 ∨ h<3) := by
  unfold barrier at *
  grind

end Talmud.ClothException
