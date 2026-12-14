import VerifiedTalmud.Catalog

namespace Talmud.CorpseDustPair
open Catalog
set_option autoImplicit false

def contrast (p : Person) (c s : Prop) := p=«shimon-bar-yochai» ∧ (¬c ∧ ¬s)

theorem first (c s : Prop) (x : ¬c) : (¬contrast «shimon-bar-yochai» c s ↔ s) := by
  unfold contrast at *
  grind

theorem other : ¬contrast «shimon-bar-yochai» True False ∧ ¬contrast «shimon-bar-yochai» False True ∧ contrast «shimon-bar-yochai» False False := by
  unfold contrast at *
  grind

end Talmud.CorpseDustPair
