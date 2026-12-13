import VerifiedTalmud.Catalog

namespace Talmud.OathMedium
open Catalog
set_option autoImplicit false

def repeatOath (p : Person) (h t : Prop) := (p=«rava» ∧ ¬h) ∨ (p=«rav-pappa» ∧ t)

theorem difference (h t : Prop) (x : t → h) : ¬(repeatOath «rava» h t ∧ repeatOath «rav-pappa» h t) ∧ ((repeatOath «rava» h t ∨ repeatOath «rav-pappa» h t) ↔ ¬h ∨ t) := by
  have distinct : «rava» ≠ «rav-pappa» := by decide
  unfold repeatOath at *
  grind

theorem result (h t : Prop) (x : t → h) : ((repeatOath «rava» h t ∨ repeatOath «rav-pappa» h t) ∧ ¬repeatOath «rava» h t) ↔ t := by
  have distinct : «rava» ≠ «rav-pappa» := by decide
  unfold repeatOath at *
  grind

end Talmud.OathMedium
