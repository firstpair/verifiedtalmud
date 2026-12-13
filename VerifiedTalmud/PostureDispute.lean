import VerifiedTalmud.Catalog

namespace Talmud.PostureDispute
open Catalog
set_option autoImplicit false

def clear (p : Person) (s : Prop) := p=«rabbi-yose-b-chalafta» ∨ p=«rabbi-meir» ∧ ¬s

theorem consensus (s : Prop) : (clear «rabbi-yose-b-chalafta» s ↔ clear «rabbi-meir» s) ↔ ¬s := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-meir» := by decide
  unfold clear at *
  grind

theorem across (p : Person) (h : clear p True ∨ clear p False) : (clear p True ↔ clear p False) ↔ p=«rabbi-yose-b-chalafta» := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-meir» := by decide
  unfold clear at *
  grind

end Talmud.PostureDispute
