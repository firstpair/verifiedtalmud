import VerifiedTalmud.Catalog

namespace Talmud.AcceptedCustom
open Catalog
set_option autoImplicit false

def relief (p : Person) (k r : Prop) := p=«rabbi-elazar-b-pedat» ∧ (r ↔ ¬k)

theorem opposite (k r : Prop) (x : relief «rabbi-elazar-b-pedat» k r) : relief «rabbi-elazar-b-pedat» (¬k) (¬r) ∧ ¬relief «rabbi-elazar-b-pedat» (¬k) r := by
  unfold relief at *
  grind

theorem compare (k r u v : Prop) (x : relief «rabbi-elazar-b-pedat» k r) (y : relief «rabbi-elazar-b-pedat» u v) : ((r ↔ v) ↔ (k ↔ u)) ∧ ((r ∧ ¬v) ↔ ¬k ∧ u) := by
  unfold relief at *
  grind

end Talmud.AcceptedCustom
