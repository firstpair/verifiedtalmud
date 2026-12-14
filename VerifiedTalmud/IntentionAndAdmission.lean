import VerifiedTalmud.Catalog

namespace Talmud.IntentionAndAdmission
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:3:22.
MODELING: Use Yohanan's explanation of the incoming case. Treat a presumption of idolatrous intent and the legal effect of such a presumption as distinct steps. -/

def reading (p : Person) (allowed : Prop) := p=«rabbi-yochanan-b-napacha» ∧ allowed

def bridge (presumed : Prop) (excluded : Prop) := presumed → excluded

def contrast (excluded : Prop) (allowed : Prop) := excluded → ¬allowed

theorem necessaryRejection (presumed : Prop) (excluded : Prop) (allowed : Prop) : reading «rabbi-yochanan-b-napacha» allowed → contrast excluded allowed → (bridge presumed excluded ↔ ¬presumed) := by
  unfold reading bridge contrast at *
  grind

theorem limitsOfTheObjection (presumed : Prop) (excluded : Prop) (allowed : Prop) : reading «rabbi-yochanan-b-napacha» allowed → presumed → ¬(bridge presumed excluded ∧ contrast excluded allowed) := by
  unfold reading bridge contrast at *
  grind

end Talmud.IntentionAndAdmission
