import VerifiedTalmud.Catalog

namespace Talmud.PalmBroom
open Catalog

/- SOURCE: Shabbat 124b:7–8.
MODELING: Use the resolution concerning protection from sun and distinguish the proposed functional context. Purpose denotes need of the broom or its location. Compare the initial attribution to Eleazar with its correction. -/

def first (p : Person) (palm : Prop) (allowed : Prop) := p=«rabbi-elazar-b-pedat» ∧ (palm → allowed)

def resolved (p : Person) (purpose : Prop) (palm : Prop) (allowed : Prop) := p=rav ∧ (allowed ↔ purpose ∨ ¬palm)

theorem contradictionLocated (purpose : Prop) (palm : Prop) (allowed : Prop) : resolved rav purpose palm allowed → (¬first «rabbi-elazar-b-pedat» palm allowed ↔ palm ∧ ¬purpose) := by
  unfold first resolved at *
  grind

theorem reverseDiagnosis (purpose : Prop) (palm : Prop) (allowed : Prop) : resolved rav purpose palm allowed → ¬allowed → palm ∧ ¬purpose ∧ ¬first «rabbi-elazar-b-pedat» palm allowed := by
  unfold first resolved at *
  grind

end Talmud.PalmBroom
