import VerifiedTalmud.Catalog

namespace Talmud.ReaderObjections
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 7:3:8.
MODELING: Model the two grounds for allowing a reader to proceed as sufficient defenses. Precedent is Rav’s appeal to Akiva. Do not require either ground to be necessary. -/

def first (p : Person) (precedent : Prop) (stop : Prop) := p=rav ∧ (precedent → ¬stop)

def second (p : Person) (custom : Prop) (stop : Prop) := p=«rav-chiya-b-ashi» ∧ (custom → ¬stop)

theorem combinedProtection (precedent : Prop) (custom : Prop) (stop : Prop) : first rav precedent stop → second «rav-chiya-b-ashi» custom stop → precedent ∨ custom → ¬stop := by
  unfold first second at *
  grind

theorem unprotectedReading (precedent : Prop) (custom : Prop) (stop : Prop) : stop → (first rav precedent stop ∧ second «rav-chiya-b-ashi» custom stop ↔ ¬precedent ∧ ¬custom) := by
  unfold first second at *
  grind

end Talmud.ReaderObjections
