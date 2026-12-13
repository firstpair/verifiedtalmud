import VerifiedTalmud.Catalog

namespace Talmud.TownExclusion
open Catalog
set_option autoImplicit false

def city (p : Person) (s : Prop) (n o : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (o≤n ∧ (s ∨ 50≤o))

theorem whole (s : Prop) (n : Nat) : (city «rabbi-yehudah-b-ilai» s n 0 ∧ ¬city «rabbi-yehudah-b-ilai» (¬s) n 0) ↔ s := by
  unfold city at *
  grind

theorem maximum (n o : Nat) (x : city «rabbi-yehudah-b-ilai» False n o) : n-o≤n-50 ∧ (n-o=n-50 ↔ o=50) := by
  unfold city at *
  grind

end Talmud.TownExclusion
