import VerifiedTalmud.Catalog

namespace Talmud.ThreeEnclosureNeeds
open Catalog
set_option autoImplicit false

def room (p : Person) (o : Prop) (n a : Nat) := p=«rav-yehudah-b-yechezkel» ∧ ((o ∧ a=n) ∨ (¬o ∧ a≤6 ∧ a≤n))

theorem shortfall (o : Prop) (n a : Nat) (x : room «rav-yehudah-b-yechezkel» o n a) (y : n>6) : (a<n ↔ ¬o) ∧ (¬o → n-6≤n-a) := by
  unfold room at *
  grind

theorem small (n : Nat) : (room «rav-yehudah-b-yechezkel» True n n ∧ room «rav-yehudah-b-yechezkel» False n n) ↔ n≤6 := by
  unfold room at *
  grind

end Talmud.ThreeEnclosureNeeds
