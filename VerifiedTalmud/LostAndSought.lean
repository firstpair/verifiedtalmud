import VerifiedTalmud.Catalog

namespace Talmud.LostAndSought
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 10:4:3.
MODELING: Judah ben Bathyra’s analogy predicts seeking. Do not identify seeking with successful restoration or select a generation for the speaker. -/

def analogy (lost : Prop) (sought : Prop) := lost → sought

def bridge (sought : Prop) (restored : Prop) := sought → restored

theorem restorationPremise (lost : Prop) (sought : Prop) (restored : Prop) : analogy lost sought → bridge sought restored → lost → restored := by
  unfold analogy bridge at *
  grind

theorem unsettledOutcome (lost : Prop) (sought : Prop) (restored : Prop) : lost → ¬restored → analogy lost sought → ¬bridge sought restored := by
  unfold analogy bridge at *
  grind

end Talmud.LostAndSought
