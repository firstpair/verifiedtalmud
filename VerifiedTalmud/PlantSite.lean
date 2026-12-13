import VerifiedTalmud.Catalog

namespace Talmud.PlantSite
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 12:2:1–2.
MODELING: Keep the leek and wheat planting footprints symbolic. Follow רבי בא בשם רב for the wheat report without inferring any relative biological size. -/

def liable (p : Person) area leek (wheat : Nat) :=
 (p=«rebbi-mattaniah» ∧ (leek≤area)) ∨ (p=rav ∧ (wheat≤area))

theorem contrast area leek (wheat : Nat) : liable «rebbi-mattaniah» area leek wheat ∧ ¬liable rav area leek wheat ↔ leek≤area ∧ area<wheat := by
  have ne : «rebbi-mattaniah» ≠ rav := by decide
  unfold liable; grind

theorem intersection area leek (wheat : Nat) : liable «rebbi-mattaniah» area leek wheat ∧ liable rav area leek wheat ↔ max leek wheat ≤ area := by
  have ne : «rebbi-mattaniah» ≠ rav := by decide
  unfold liable; grind

end Talmud.PlantSite
