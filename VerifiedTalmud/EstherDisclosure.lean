import VerifiedTalmud.Catalog

namespace Talmud.EstherDisclosure
open Catalog
set_option autoImplicit false

def fresh (p : Person) (r c d : Prop) := p=«esther» ∧ (d ∧ ¬(r ∧ c))

theorem answer (r c d : Prop) (x : r) (y : c) : ¬fresh «esther» r c d ∧ ¬fresh «esther» r c True := by
  unfold fresh at *
  grind

theorem gap (r c : Prop) : (fresh «esther» r c True ∧ r) ↔ r ∧ ¬c := by
  unfold fresh at *
  grind

end Talmud.EstherDisclosure
