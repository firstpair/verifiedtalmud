import VerifiedTalmud.Catalog

namespace Talmud.RedemptionOverride
open Catalog
set_option autoImplicit false

def route (p : Person) (a e r : Prop) := p=«rav-nahman-b-yitzhak» ∧ ((a ∧ ¬e → r) ∧ (e → ¬r))

theorem answer (a e : Prop) : route «rav-nahman-b-yitzhak» a e False ↔ (a → e) := by
  unfold route at *
  grind

theorem inference (a e r : Prop) (x : route «rav-nahman-b-yitzhak» a e r) (k : a) : (r ↔ ¬e) ∧ ¬(route «rav-nahman-b-yitzhak» a (¬e) r) := by
  unfold route at *
  by_cases y : e <;> grind

end Talmud.RedemptionOverride
