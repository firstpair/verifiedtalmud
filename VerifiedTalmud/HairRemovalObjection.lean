import VerifiedTalmud.Catalog

namespace Talmud.HairRemovalObjection
open Catalog

/- SOURCE: Shabbat 50b:3–4.
MODELING: Take the objection to the attribution to Yehuda as assuming that a washing which would remove hair is precluded. The replies vary the case to avert the effect rather than denying the permission. -/

def rule (p : Person) (washing : Prop) (removes : Prop) (allowed : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (washing ∧ removes → ¬allowed)

theorem inferenceFromPermission (washing : Prop) (removes : Prop) (allowed : Prop) : rule «rabbi-yehudah-b-ilai» washing removes allowed → washing → allowed → ¬removes := by
  unfold rule at *
  grind

theorem necessaryNarrowing (washing : Prop) (removes : Prop) (allowed : Prop) : washing → allowed → (rule «rabbi-yehudah-b-ilai» washing removes allowed ↔ ¬(washing → removes)) := by
  unfold rule at *
  grind

end Talmud.HairRemovalObjection
