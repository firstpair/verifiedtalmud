import VerifiedTalmud.Catalog

namespace Talmud.AvCutoff
open Catalog

/- SOURCE: Bava Batra 121b:4.
MODELING: Use dates within Av. Rabba and Rav Yosef place cessation on the fifteenth. Only the seasonal cutoff is modeled. -/

def beforeEnd (p : Person) (day : Nat) := p=«rav-yosef-b-chiyya» ∧ day<15

theorem lastDate (day : Nat) : beforeEnd «rav-yosef-b-chiyya» day ∧ ¬beforeEnd «rav-yosef-b-chiyya» (day+1) ↔ day=14 := by
  unfold beforeEnd at *
  grind

theorem maximumDelay (day : Nat) (delay : Nat) : beforeEnd «rav-yosef-b-chiyya» day → (beforeEnd «rav-yosef-b-chiyya» (day+delay) ↔ delay≤14-day) := by
  unfold beforeEnd at *
  grind

end Talmud.AvCutoff
