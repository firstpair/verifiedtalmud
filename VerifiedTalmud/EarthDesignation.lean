import VerifiedTalmud.Catalog

namespace Talmud.EarthDesignation
open Catalog

/- SOURCE: Shabbat 50a:12.
MODELING: Rav Yehuda’s basket subject to Mar Zutra’s dedicated corner. Test availability for successive uses of a finite stock. -/

def available (p : Person) (quantity : Nat) (used : Nat) (needed : Nat) (corner : Prop) := p=«rav-yehudah-b-yechezkel» ∧ corner ∧ used+needed≤quantity

theorem residualCapacity (quantity : Nat) (used : Nat) (needed : Nat) (corner : Prop) : used≤quantity → (available «rav-yehudah-b-yechezkel» quantity used needed corner ↔ corner ∧ needed≤quantity-used) := by
  unfold available at *
  grind

theorem orderOfUses (quantity : Nat) (used : Nat) (needed : Nat) (corner : Prop) : available «rav-yehudah-b-yechezkel» quantity used needed corner ↔ available «rav-yehudah-b-yechezkel» quantity needed used corner := by
  unfold available at *
  grind

end Talmud.EarthDesignation
