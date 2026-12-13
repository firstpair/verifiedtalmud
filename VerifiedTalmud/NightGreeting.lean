import VerifiedTalmud.Catalog

namespace Talmud.NightGreeting
open Catalog
set_option autoImplicit false

def visitor (p : Person) (d n : Prop) := p=«joshua» ∧ (n ∧ (d → ¬n))

theorem exclude (d n : Prop) (h : visitor «joshua» d n) : ¬d ∧ ¬visitor «joshua» True n := by
  unfold visitor at *
  grind

theorem test (d n : Prop) (x : visitor «joshua» d n) (l : Prop) (y : d ∨ l) : l ∧ ¬(l → d) := by
  unfold visitor at *
  grind

end Talmud.NightGreeting
