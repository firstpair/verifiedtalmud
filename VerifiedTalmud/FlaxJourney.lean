import VerifiedTalmud.Catalog

namespace Talmud.FlaxJourney
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 6:1:2.
MODELING: Use Hiyya’s payment in the wet flax incident. Compare it to a hypothetical duty limited to the round trip, explicitly distinguishing the voluntary supplement. -/

def payment (p : Person) (outward : Nat) (returnFee : Nat) (full : Nat) (extra : Nat) := p=«rabbi-chiyya» ∧ full=outward+returnFee+extra

theorem voluntaryMargin (outward : Nat) (returnFee : Nat) (full : Nat) (extra : Nat) : payment «rabbi-chiyya» outward returnFee full extra → (outward+returnFee<full ↔ 0<extra) := by
  unfold payment at *
  grind

theorem dominantGift (outward : Nat) (returnFee : Nat) (full : Nat) (extra : Nat) : payment «rabbi-chiyya» outward returnFee full extra → (2*extra>full ↔ outward+returnFee<extra) := by
  unfold payment at *
  grind

end Talmud.FlaxJourney
