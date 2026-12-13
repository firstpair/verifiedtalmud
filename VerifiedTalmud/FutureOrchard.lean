import VerifiedTalmud.Catalog

namespace Talmud.FutureOrchard
open Catalog

/- SOURCE: Ketubot 112b:3.
MODELING: Rav’s prediction includes every previously barren tree in the land. For a fixed finite stand assume existing fruit trees persist and no trees are added. -/

def futureOrchard (p : Person) (barren : Nat) (bearing : Nat) (future : Nat) := p=rav ∧ (future=barren+bearing)

theorem criterion (barren : Nat) (bearing : Nat) (future : Nat) (h : futureOrchard rav barren bearing future) : future-bearing=barren := by
  unfold futureOrchard at *
  grind

theorem consequence (barren : Nat) (bearing : Nat) (future : Nat) (h : futureOrchard rav barren bearing future) : bearing<future ↔ 0<barren := by
  unfold futureOrchard at *
  grind

end Talmud.FutureOrchard
