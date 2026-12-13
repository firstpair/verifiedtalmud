import VerifiedTalmud.Catalog

namespace Talmud.PrayerSignatures
open Catalog

/- SOURCE: Pesachim 117b:9–10.
MODELING: Rabba bar Sheila assigns different conclusions to the prayer and the haftara blessing. Code true as Shield of David and false as the flourishing horn of salvation. Only these two contexts and endings are compared. -/

def fits (p : Person) (haftara shield : Prop) := p=«rabba-bar-sheila» ∧ (haftara ↔ shield)

theorem swap (h s : Prop) : fits «rabba-bar-sheila» (¬h) (¬s) ↔ fits «rabba-bar-sheila» h s := by
  unfold fits at *
  grind

theorem separate (s : Prop) : fits «rabba-bar-sheila» True s ↔ ¬fits «rabba-bar-sheila» False s := by
  unfold fits at *
  grind

end Talmud.PrayerSignatures
