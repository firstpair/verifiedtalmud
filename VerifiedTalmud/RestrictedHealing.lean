import VerifiedTalmud.Catalog

namespace Talmud.RestrictedHealing
open Catalog
set_option autoImplicit false

def appeal (p : Person) (r h a : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (r ∧ ¬a ∧ (h → a))

theorem rejection (r h a : Prop) (x : appeal «rabbi-yishmael-b-elisha» r h a) : ¬h ∧ ¬(r → a) := by
  unfold appeal at *
  grind

theorem conflict (r h a : Prop) (x : appeal «rabbi-yishmael-b-elisha» r h a) (u : Prop) (k : r ∧ u → a) : ¬u ∧ ¬h := by
  unfold appeal at *
  grind

end Talmud.RestrictedHealing
