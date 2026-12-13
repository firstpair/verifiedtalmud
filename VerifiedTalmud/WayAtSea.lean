import VerifiedTalmud.Catalog

namespace Talmud.WayAtSea
open Catalog

/- SOURCE: Chullin 139b:7–9.
MODELING: Compare Rav's sea case and the rejected extension from an eagle's way. Treat the broader reading as inclusive of either description and hold other nest conditions fixed. -/

def plain (p : Person) (available : Prop) (plainWay : Prop) := p=rav ∧ ¬available ∧ plainWay

def broad (available : Prop) (plainWay : Prop) (qualifiedWay : Prop) := ¬available ∧ (plainWay ∨ qualifiedWay)

theorem limitOfTheExtension (available : Prop) (plainWay : Prop) (qualifiedWay : Prop) : broad available plainWay qualifiedWay ∧ ¬plain rav available plainWay ↔ ¬available ∧ qualifiedWay ∧ ¬plainWay := by
  unfold plain broad at *
  grind

theorem whenAvailabilityDecides (plainWay : Prop) : ¬(plain rav True plainWay ↔ plain rav False plainWay) ↔ plainWay := by
  unfold plain at *
  grind

end Talmud.WayAtSea
