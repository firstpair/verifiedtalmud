import VerifiedTalmud.Catalog

namespace Talmud.WheatDepthReport
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 9:2:24.
MODELING: Rav Yehuda's reported fifty-cubit reach of wheat roots. Partition that reported length between an assumed upper soil layer and the part below it. No botanical claim. -/

def partition (p : Person) (depth : Nat) (surface : Nat) (below : Nat) := p=«rav-yehudah-b-yechezkel» ∧ depth=50 ∧ surface+below=depth

theorem majorityBelow (depth : Nat) (surface : Nat) (below : Nat) : partition «rav-yehudah-b-yechezkel» depth surface below → (surface<below ↔ surface<25) := by
  unfold partition at *
  grind

theorem equalPortions (depth : Nat) (surface : Nat) (below : Nat) : partition «rav-yehudah-b-yechezkel» depth surface below → surface=below → surface=25 ∧ below=25 := by
  unfold partition at *
  grind

end Talmud.WheatDepthReport
