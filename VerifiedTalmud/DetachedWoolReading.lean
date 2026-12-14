import VerifiedTalmud.Catalog

namespace Talmud.DetachedWoolReading
open Catalog

/- SOURCE: Bekhorot 25b:1–4.
MODELING: Use the corrected account in Yose's objection. Died distinguishes natural death from slaughter after the wool was set aside. -/

def akavyah (p : Person) (permit : Prop) := p=«akavyah-b-mahalalel» ∧ permit

def sages (died : Prop) (permit : Prop) := permit ↔ ¬died

theorem readingAgreement (died : Prop) (permit : Prop) : akavyah «akavyah-b-mahalalel» permit ∧ sages died permit ↔ permit ∧ ¬died := by
  unfold akavyah sages at *
  grind

theorem divergentRulings (died : Prop) (permit : Prop) : ¬(akavyah «akavyah-b-mahalalel» permit ↔ sages died permit) ↔ died := by
  unfold akavyah sages at *
  grind

end Talmud.DetachedWoolReading
