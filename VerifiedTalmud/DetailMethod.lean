import VerifiedTalmud.Catalog

namespace Talmud.DetailMethod
open Catalog
set_option autoImplicit false

def includes (p : Person) (h m : Prop) := h ∧ (p=«rabbi-yose-b-yehudah» ∨ p=«rabi» ∧ m)

theorem difference (h m : Prop) : (includes «rabbi-yose-b-yehudah» h m ∧ ¬includes «rabi» h m) ↔ h ∧ ¬m := by
  have distinct : «rabbi-yose-b-yehudah» ≠ «rabi» := by decide
  unfold includes at *
  grind

theorem material (h : Prop) : (includes «rabi» h True ∧ ¬includes «rabi» h False) ↔ h := by
  have distinct : «rabbi-yose-b-yehudah» ≠ «rabi» := by decide
  unfold includes at *
  grind

end Talmud.DetailMethod
