import VerifiedTalmud.Catalog

namespace Talmud.CisternPermissions
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 4:11:1.
MODELING: For the middle group of incidents alone read the anonymous instruction as allowing only sale and Simeon as allowing consumption too. Count units consumed or sold from one lot without exceeding it. -/

def feasible (p : Option Person) (stock consume sell : Nat) :=
  consume+sell≤stock ∧ (consume=0 ∨ p=some «shimon-bar-yochai»)

theorem different (n c s : Nat) : (feasible (some «shimon-bar-yochai») n c s ∧ ¬feasible none n c s) ↔ c+s≤n ∧ 0<c := by
  unfold feasible at *
  grind

theorem exchange (n c s : Nat) (h : feasible (some «shimon-bar-yochai») n c s) : feasible none n 0 (s+c) := by
  unfold feasible at *
  grind

end Talmud.CisternPermissions
