import VerifiedTalmud.Catalog

namespace Talmud.ChoicerReplacement
open Catalog
set_option autoImplicit false

def analogy (p : Person) (r m : Prop) := p=«rabbi-shimon-b-lakish» ∧ r ∧ m

theorem gap (r m : Prop) : r ∧ ¬analogy «rabbi-shimon-b-lakish» r m ↔ r ∧ ¬m := by
  unfold analogy at *
  grind

theorem compare (r m n : Prop) (a : analogy «rabbi-shimon-b-lakish» r m) : (analogy «rabbi-shimon-b-lakish» r n ↔ (m ↔ n)) ∧ r := by
  unfold analogy at *
  grind

end Talmud.ChoicerReplacement
