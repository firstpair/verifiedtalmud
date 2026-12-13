import VerifiedTalmud.Catalog

namespace Talmud.AdultAnalogy
open Catalog
set_option autoImplicit false

def age (p : Person) (m w : Prop) := p=«rabbi-meir» ∧ (m ∧ w)

theorem difference (m w : Prop) : (m ∧ ¬age «rabbi-meir» m w) ↔ m ∧ ¬w := by
  unfold age at *
  grind

theorem relevance (m : Prop) : (age «rabbi-meir» m True ↔ age «rabbi-meir» m False) ↔ ¬m := by
  unfold age at *
  grind

end Talmud.AdultAnalogy
