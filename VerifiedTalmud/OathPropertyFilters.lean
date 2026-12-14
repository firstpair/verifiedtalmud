import VerifiedTalmud.Catalog

namespace Talmud.OathPropertyFilters
open Catalog
set_option autoImplicit false

def passes (p : Person) (v f m q : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (v ∧ f ∧ m ∧ ¬q)

theorem penalty (v f m : Prop) : (passes «rabbi-yishmael-b-elisha» v f m False ∧ ¬passes «rabbi-yishmael-b-elisha» v f m True) ↔ v ∧ f ∧ m := by
  unfold passes at *
  grind

theorem independent (v f : Prop) : (passes «rabbi-yishmael-b-elisha» v f True False ∧ ¬passes «rabbi-yishmael-b-elisha» v f False False) ↔ v ∧ f := by
  unfold passes at *
  grind

end Talmud.OathPropertyFilters
