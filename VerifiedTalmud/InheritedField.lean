import VerifiedTalmud.Catalog

namespace Talmud.InheritedField
open Catalog
set_option autoImplicit false

def successor (l f a : Prop) := ((l ↔ ¬f) ∧ (a ↔ f))

theorem direction (l f a : Prop) (x : successor l f a) : (l ↔ ¬a) ∧ ¬(l ↔ a) := by
  unfold successor at *
  grind

theorem cross (l f a : Prop) (x : successor l f a) : successor (¬l) (¬f) (¬a) ∧ ¬successor (¬l) f a := by
  unfold successor at *
  grind

end Talmud.InheritedField
