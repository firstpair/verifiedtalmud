import VerifiedTalmud.Catalog

namespace Talmud.JointTeaching
open Catalog
set_option autoImplicit false

def heard (p : Person) (a h x : Prop) := p=«rabbi-yitzhak-nappaha» ∧ (x → a) ∧ (¬x → h)

theorem both (a h x : Prop) : heard «rabbi-yitzhak-nappaha» a h x ∧ heard «rabbi-yitzhak-nappaha» a h (¬x) ↔ a ∧ h := by
  unfold heard at *
  grind

theorem infer (a h x : Prop) (b : heard «rabbi-yitzhak-nappaha» a h x) : (¬heard «rabbi-yitzhak-nappaha» a h (¬x) ↔ ¬(a ∧ h)) := by
  unfold heard at *
  grind

end Talmud.JointTeaching
