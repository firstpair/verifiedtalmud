import VerifiedTalmud.Catalog

namespace Talmud.ArrayContact
open Catalog
set_option autoImplicit false

def placement (p : Person) (n t a r : Prop) := p=«abba-shaul» ∧ ((a ↔ n) ∧ (r ↔ t))

theorem divide (n t a r : Prop) (x : placement «abba-shaul» n t a r) : (¬(a ↔ r) ↔ ¬(n ↔ t)) := by
  unfold placement at *
  grind

theorem shared (n t a r : Prop) (x : placement «abba-shaul» n t a r) (h : t → n) : (r → a) ∧ (¬(a → r) ↔ n ∧ ¬t) := by
  unfold placement at *
  grind

end Talmud.ArrayContact
