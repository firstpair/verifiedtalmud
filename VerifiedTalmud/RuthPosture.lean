import VerifiedTalmud.Catalog

namespace Talmud.RuthPosture
open Catalog

/- SOURCE: Shabbat 113b:8.
MODELING: The baraita’s two categories of stalks, counting one pickup per stalk and no other posture. -/

def conduct (p : Person) (upright : Nat) (fallen : Nat) (standing : Nat) (sitting : Nat) := p=«ruth» ∧ standing=upright ∧ sitting=fallen

theorem equalShares (upright : Nat) (fallen : Nat) (standing : Nat) (sitting : Nat) : conduct «ruth» upright fallen standing sitting → (2*standing=upright+fallen ↔ upright=fallen) := by
  unfold conduct at *
  grind

theorem reconstructRemainder (upright : Nat) (fallen : Nat) (standing : Nat) (sitting : Nat) : conduct «ruth» upright fallen standing sitting → sitting=upright+fallen-standing := by
  unfold conduct at *
  grind

end Talmud.RuthPosture
