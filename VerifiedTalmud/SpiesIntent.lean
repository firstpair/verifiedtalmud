import VerifiedTalmud.Catalog

namespace Talmud.SpiesIntent
open Catalog

/- SOURCE: Sotah 34b:4.
MODELING: Hiyya bar Abba infers an exclusive aim from a verbal parallel. Distinguish adopting the shared sense from excluding additional motives. -/

def interpretation (p : Person) (root : Prop) (transfer : Prop) (shame : Prop) := p=«rabbi-chiyya-b-abba» ∧ (root ∧ transfer → shame)

def exclusive (shame : Prop) (otherAim : Prop) := shame ∧ ¬otherAim

theorem additionalPremise (root : Prop) (transfer : Prop) (shame : Prop) (otherAim : Prop) : interpretation «rabbi-chiyya-b-abba» root transfer shame → root → transfer → (exclusive shame otherAim ↔ ¬otherAim) := by
  unfold interpretation exclusive at *
  grind

theorem transferMatters (root : Prop) (transfer : Prop) : root → ¬transfer → interpretation «rabbi-chiyya-b-abba» root transfer False ∧ interpretation «rabbi-chiyya-b-abba» root transfer True := by
  unfold interpretation at *
  grind

end Talmud.SpiesIntent
