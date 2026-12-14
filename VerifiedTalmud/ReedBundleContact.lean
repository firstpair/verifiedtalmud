import VerifiedTalmud.Catalog

namespace Talmud.ReedBundleContact
open Catalog
set_option autoImplicit false

def candidate (p : Person) (l : Prop) (d : Nat) := p=«rav-yehudah-b-yechezkel» ∧ (l ∧ d≥4)

theorem distance (d : Nat) (l : Prop) (x : d≥4) : (candidate «rav-yehudah-b-yechezkel» l d ↔ l) ∧ ¬candidate «rav-yehudah-b-yechezkel» False (d+d) := by
  unfold candidate at *
  grind

theorem split (a b : Nat) (x : a<4) (k : candidate «rav-yehudah-b-yechezkel» True (a+b)) : 0<b ∧ 4-a≤b := by
  unfold candidate at *
  grind

end Talmud.ReedBundleContact
