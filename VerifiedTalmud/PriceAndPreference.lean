import VerifiedTalmud.Catalog

namespace Talmud.PriceAndPreference
open Catalog

/- SOURCE: Avodah Zarah 72a:4–6.
MODELING: Contrast Yosef's award of the field with Abaye's inference from the wine sale and the possible domain objection. -/

def award (p : Person) (acquired : Prop) (fixed : Prop) := p=«rav-yosef-b-chiyya» ∧ acquired ∧ ¬fixed

def transfer (p : Person) (acquired : Prop) (fixed : Prop) := p=abaye ∧ (acquired → fixed)

def narrow (acquired : Prop) (fixed : Prop) (wine : Prop) := wine ∧ acquired → fixed

theorem collision (acquired : Prop) (fixed : Prop) : award «rav-yosef-b-chiyya» acquired fixed → ¬transfer abaye acquired fixed := by
  unfold award transfer at *
  grind

theorem localizingTheAnalogy (acquired : Prop) (fixed : Prop) (wine : Prop) : award «rav-yosef-b-chiyya» acquired fixed → (narrow acquired fixed wine ↔ ¬wine) := by
  unfold award narrow at *
  grind

end Talmud.PriceAndPreference
