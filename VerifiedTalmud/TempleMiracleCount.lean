import VerifiedTalmud.Catalog

namespace Talmud.TempleMiracleCount
open Catalog

/- SOURCE: Yoma 21a:4–5.
MODELING: Follow the list's ten-count and replace the two Jerusalem entries with the two Temple reports, holding the remaining grouping fixed. -/

def account (total : Nat) (city : Nat) (temple : Nat) := total=10 ∧ city=2 ∧ total=city+temple

theorem sameTotal (total : Nat) (city : Nat) (added : Nat) (temple : Nat) : account total city temple → (temple+added=total ↔ added=2) := by
  unfold account at *
  grind

theorem doubleCounting (total : Nat) (city : Nat) (added : Nat) (temple : Nat) : account total city temple → added=2 → total+added=temple+4 := by
  unfold account at *
  grind

end Talmud.TempleMiracleCount
