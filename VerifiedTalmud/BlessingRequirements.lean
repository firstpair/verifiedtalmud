import VerifiedTalmud.Catalog

namespace Talmud.BlessingRequirements
open Catalog

/- SOURCE: Berakhot 40b:10–11.
MODELING: Keep Rav's and Rabbi Yohanan's formulations as necessary conditions. Test both against an alleged valid blessing without a sufficiency assumption. -/

def nameRule (p : Person) (valid : Prop) (named : Prop) := p=rav ∧ (valid → named)

def kingRule (p : Person) (valid : Prop) (sovereignty : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (valid → sovereignty)

theorem exclusiveObjection (valid : Prop) (named : Prop) (sovereignty : Prop) : ¬(nameRule rav valid named ↔ kingRule «rabbi-yochanan-b-napacha» valid sovereignty) ↔ valid ∧ ¬(named ↔ sovereignty) := by
  unfold nameRule kingRule at *
  grind

theorem jointRejection (valid : Prop) (named : Prop) (sovereignty : Prop) : nameRule rav valid named → kingRule «rabbi-yochanan-b-napacha» valid sovereignty → ¬(named ∧ sovereignty) → ¬valid := by
  unfold nameRule kingRule at *
  grind

end Talmud.BlessingRequirements
