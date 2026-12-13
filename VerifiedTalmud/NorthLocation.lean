import VerifiedTalmud.Catalog

namespace Talmud.NorthLocation
open Catalog

/- SOURCE: Zevachim 48b:13–14.
MODELING: Compare the two stated spatial qualifications. No assignment of Ahiyya to a namesake. -/

def both (objectNorth : Prop) (personNorth : Prop) := objectNorth ∧ personNorth

def objectOnly (objectNorth : Prop) := objectNorth

theorem separatedLocations (objectNorth : Prop) (personNorth : Prop) : objectOnly objectNorth ∧ ¬both objectNorth personNorth ↔ objectNorth ∧ ¬personNorth := by
  unfold both objectOnly at *
  grind

theorem coincidentPlacement (objectNorth : Prop) (personNorth : Prop) : (objectNorth ↔ personNorth) → (objectOnly objectNorth ↔ both objectNorth personNorth) := by
  unfold both objectOnly at *
  grind

end Talmud.NorthLocation
