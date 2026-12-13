import VerifiedTalmud.Catalog

namespace Talmud.AdjacentPeriods
open Catalog
set_option autoImplicit false

def period (p : Person) (e n d : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((e → d ∧ ¬n) ∧ (¬e → n ∧ ¬d))

theorem separation (e n d : Prop) (x : period «rabbi-yehudah-b-ilai» e n d) : (n ↔ ¬d) ∧ (e ↔ ¬n) := by
  unfold period at *
  grind

theorem contrast (n d : Prop) : (period «rabbi-yehudah-b-ilai» True n d ∨ period «rabbi-yehudah-b-ilai» False n d) ↔ (n ↔ ¬d) := by
  unfold period at *
  grind

end Talmud.AdjacentPeriods
