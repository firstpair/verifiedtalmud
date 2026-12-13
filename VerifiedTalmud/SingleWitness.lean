import VerifiedTalmud.Catalog

namespace Talmud.SingleWitness
open Catalog

/- SOURCE: Sanhedrin 57b:2–4.
MODELING: Yehuda derives separate one-judge and one-witness minima in the quoted tradition. Treat the numbers as role counts, not a requirement that distinct people occupy them. -/

def singleWitness (p : Person) (judges : Nat) (witnesses : Nat) := p=«rav-yehudah-b-yechezkel» ∧ (1≤judges ∧ 1≤witnesses)

theorem criterion (judges : Nat) (witnesses : Nat) (h : singleWitness «rav-yehudah-b-yechezkel» judges witnesses) : 2≤judges+witnesses := by
  unfold singleWitness at *
  grind

theorem consequence (judges : Nat) (witnesses : Nat) (h : singleWitness «rav-yehudah-b-yechezkel» judges witnesses) (k : judges+witnesses=2) : judges=1 ∧ witnesses=1 := by
  unfold singleWitness at *
  grind

end Talmud.SingleWitness
