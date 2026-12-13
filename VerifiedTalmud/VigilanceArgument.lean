import VerifiedTalmud.Catalog

namespace Talmud.VigilanceArgument
open Catalog
set_option autoImplicit false

def care (p : Person) (t g c : Prop) := p=«rabbi-yonah» ∧ ((t → c) ∧ (g → ¬c))

theorem comparison (t g c : Prop) (x : care «rabbi-yonah» t g c) (a : t) : c ∧ ¬g := by
  unfold care at *
  grind

theorem scope (t g : Prop) : (care «rabbi-yonah» t g True ∨ care «rabbi-yonah» t g False) ↔ ¬(t ∧ g) := by
  unfold care at *
  grind

end Talmud.VigilanceArgument
