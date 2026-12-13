import VerifiedTalmud.Catalog

namespace Talmud.ArrangementDirection
open Catalog

/- SOURCE: Beitzah 32b:15.
MODELING: Distinguish the two strict orders in Yehuda's festival arrangement rule. Times are discrete. Simultaneous placement is left outside the two reported sequences. -/

def allowed (p : Person) (top : Nat) (bottom : Nat) := p=«rav-yehudah-b-yechezkel» ∧ top<bottom

def barred (p : Person) (top : Nat) (bottom : Nat) := p=«rav-yehudah-b-yechezkel» ∧ bottom<top

theorem exactBoundary (top : Nat) (bottom : Nat) : ¬allowed «rav-yehudah-b-yechezkel» top bottom ∧ ¬barred «rav-yehudah-b-yechezkel» top bottom ↔ top=bottom := by
  unfold allowed barred at *
  grind

theorem reversalMargin (top : Nat) (bottom : Nat) (delay : Nat) : allowed «rav-yehudah-b-yechezkel» top bottom → (barred «rav-yehudah-b-yechezkel» (top+delay) bottom ↔ bottom-top<delay) ∧ (delay=bottom-top → ¬allowed «rav-yehudah-b-yechezkel» (top+delay) bottom) := by
  unfold allowed barred at *
  grind

end Talmud.ArrangementDirection
