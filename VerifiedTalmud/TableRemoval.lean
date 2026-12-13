import VerifiedTalmud.Catalog

namespace Talmud.TableRemoval
open Catalog

/- SOURCE: Chullin 105b:6–8.
MODELING: For the recounted table practice with a cup held, apply all three qualifications, taking outside four cubits as strictly beyond four. Needed includes the spice utensils of Mar bar Rav Ashi. -/

def concern (distance : Nat) (returns : Prop) (needed : Prop) := ¬returns ∧ 4<distance ∧ needed

theorem distanceBoundary (distance : Nat) (returns : Prop) (needed : Prop) : ¬returns → needed → (concern distance returns needed ↔ 5≤distance) := by
  unfold concern at *
  grind

theorem independentExceptions (distance : Nat) (returns : Prop) (needed : Prop) : 4<distance → (¬concern distance returns needed ↔ returns ∨ ¬needed) := by
  unfold concern at *
  grind

end Talmud.TableRemoval
