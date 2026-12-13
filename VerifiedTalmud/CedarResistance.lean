import VerifiedTalmud.Catalog

namespace Talmud.CedarResistance
open Catalog
set_option autoImplicit false

def stand (p : Person) (s r c : Prop) := p=«balaam» ∧ ((r ∧ (c ↔ ¬s)))

theorem reversal (s r c : Prop) (x : stand «balaam» s r c) : (r ∧ ¬c ↔ s) ∧ (c → r) := by
  unfold stand at *
  grind

theorem indistinct (s r c : Prop) (x : stand «balaam» s r c) : (r ↔ c) ↔ ¬s := by
  unfold stand at *
  grind

end Talmud.CedarResistance
