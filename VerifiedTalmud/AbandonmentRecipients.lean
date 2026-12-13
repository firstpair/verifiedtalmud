import VerifiedTalmud.Catalog

namespace Talmud.AbandonmentRecipients
open Catalog

/- SOURCE: Jerusalem Talmud Peah 6:1:2–3.
MODELING: Yohanan’s explanation for Shammai’s school allows abandonment for the poor alone. Lakish’s explanation for Hillel’s school requires inclusion of both groups. -/

def first (p : Person) (poor : Prop) := p=«rabbi-yochanan-b-napacha» ∧ poor

def second (p : Person) (poor : Prop) (rich : Prop) := p=«rabbi-shimon-b-lakish» ∧ poor ∧ rich

theorem selectiveRelinquishment (poor : Prop) (rich : Prop) : first «rabbi-yochanan-b-napacha» poor ∧ ¬second «rabbi-shimon-b-lakish» poor rich ↔ poor ∧ ¬rich := by
  unfold first second at *
  grind

theorem noEnrichmentSubstitute (poor : Prop) (rich : Prop) : rich → ((second «rabbi-shimon-b-lakish» poor rich ↔ first «rabbi-yochanan-b-napacha» poor) ∧ (¬second «rabbi-shimon-b-lakish» poor rich ↔ ¬poor)) := by
  unfold first second at *
  grind

end Talmud.AbandonmentRecipients
