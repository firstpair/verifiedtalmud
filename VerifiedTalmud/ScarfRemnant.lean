import VerifiedTalmud.Catalog

namespace Talmud.ScarfRemnant
open Catalog
set_option autoImplicit false

def cut (p : Person) (k : Prop) (n : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (k ∨ n<5)

theorem contrast (k : Prop) (n : Nat) : (cut «rabbi-yehudah-b-ilai» k n ∧ ¬(n<5)) ↔ k ∧ n≥5 := by
  unfold cut at *
  grind

theorem reduce (n d : Nat) (x : n≥5) : (cut «rabbi-yehudah-b-ilai» False (n-d) ↔ n-5<d) := by
  unfold cut at *
  grind

end Talmud.ScarfRemnant
