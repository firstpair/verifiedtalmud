import VerifiedTalmud.Catalog

namespace Talmud.PreparationsBeforeShabbat
open Catalog
set_option autoImplicit false

def override (p : Person) (m i : Prop) := p=«rabbi-akiva» ∧ (m ∧ ¬i)

theorem prior (m i : Prop) (k : i) : ¬override «rabbi-akiva» m i ∧ ¬override «rabbi-akiva» True i := by
  unfold override at *
  grind

theorem distinction (m i : Prop) : (override «rabbi-akiva» m i ∧ ¬override «rabbi-akiva» m True) ↔ m ∧ ¬i := by
  unfold override at *
  grind

end Talmud.PreparationsBeforeShabbat
