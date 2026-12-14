import VerifiedTalmud.Catalog

namespace Talmud.ChainEndpoints
open Catalog

/- SOURCE: Sotah 30a:10–13.
MODELING: Depth counts successive affected contacts after the first degree, including the final disqualification. No identification of the unqualified tanna Elazar. -/

def ordinary (depth : Nat) := 1≤depth ∧ depth≤1

def offering (depth : Nat) := 1≤depth ∧ depth≤2

def sacred (depth : Nat) := 1≤depth ∧ depth≤3

theorem middleTier (depth : Nat) : offering depth ∧ ¬ordinary depth ↔ depth=2 ∧ sacred depth := by
  unfold ordinary offering sacred at *
  grind

theorem uniqueFinalContact (depth : Nat) : sacred depth ∧ ¬offering depth ∧ ¬ordinary depth ↔ depth=3 := by
  unfold ordinary offering sacred at *
  grind

end Talmud.ChainEndpoints
