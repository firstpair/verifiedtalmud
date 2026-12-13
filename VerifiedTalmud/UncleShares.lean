import VerifiedTalmud.Catalog

namespace Talmud.UncleShares
open Catalog

/- SOURCE: Bava Batra 118b:11–12.
MODELING: Count separately the three heads in the baraita and one additional head per paternal uncle. No equal economic values assumed. -/

def account (uncles : Nat) (total : Nat) := (uncles=1 ∨ uncles=2) ∧ total=3+uncles

theorem identifyingReading (uncles : Nat) (total : Nat) : account uncles total → (total>4 ↔ uncles=2) := by
  unfold account at *
  grind

theorem baseInsufficient (uncles : Nat) (total : Nat) : account uncles total → 3<total ∧ total≤5 := by
  unfold account at *
  grind

end Talmud.UncleShares
