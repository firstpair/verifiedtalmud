import VerifiedTalmud.Catalog

namespace Talmud.CityBath
open Catalog
set_option autoImplicit false

def immediate (p : Person) (n g : Nat) (s r : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (g>n ∨ (s ∧ r))

theorem additional (n g : Nat) (s r : Prop) : (immediate «rabbi-yehudah-b-ilai» n g s r ∧ ¬(g>n)) ↔ g≤n ∧ s ∧ r := by
  unfold immediate at *
  grind

theorem tie (n : Nat) (s r : Prop) : (immediate «rabbi-yehudah-b-ilai» n (n+1) s r ∧ ¬ immediate «rabbi-yehudah-b-ilai» n n s r) ↔ ¬s ∨ ¬r := by
  unfold immediate at *
  grind

end Talmud.CityBath
