import VerifiedTalmud.Catalog

namespace Talmud.UnknownWatch
open Catalog
set_option autoImplicit false

def barred (p : Person) (w k : Prop) (s d t : Nat) := p=«abaye» ∧ ((¬w ∨ (s≤t ∧ t<s+7)) ∧ (¬k ∨ t=d))

theorem unknown (s d : Nat) (x : s≤d) (y : d<s+7) : barred «abaye» False False s d (s+7) ∧ ¬barred «abaye» True False s d (s+7) ∧ barred «abaye» True True s d d := by
  unfold barred at *
  grind

theorem gap (s d t : Nat) : (barred «abaye» True False s d t ∧ ¬barred «abaye» True True s d t) ↔ s≤t ∧ t<s+7 ∧ t≠d := by
  unfold barred at *
  grind

end Talmud.UnknownWatch
