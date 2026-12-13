import VerifiedTalmud.Catalog

namespace Talmud.HallelOrdering
open Catalog
set_option autoImplicit false

def priority (p : Person) (r : Prop) (h m : Nat) := p=«rav-pappa» ∧ ((r → h<m) ∧ (¬r → m<h))

theorem observe (r : Prop) (h m : Nat) (x : priority «rav-pappa» r h m) : (h<m ↔ r) ∧ h≠m := by
  unfold priority at *
  grind

theorem incompatible (h m : Nat) (h₁ : priority «rav-pappa» True h m) : ¬priority «rav-pappa» False h m ∧ priority «rav-pappa» False m h := by
  unfold priority at *
  grind

end Talmud.HallelOrdering
