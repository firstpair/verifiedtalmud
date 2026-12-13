import VerifiedTalmud.Catalog
/-! 16b:8–10. ENUMERATION Compare the three cumulative counts in Abaye’s teaching. -/
namespace Talmud.AbayeCounts
open Catalog

inductive Kind where | putita | ant | wasp deriving DecidableEq
def sets (p : Person) (k : Kind) : Nat :=
  if p = «abaye» then match k with | .putita => 2+2 | .ant => 2+3 | .wasp => 2+3+1 else 0

theorem identify (k j : Kind) : sets «abaye» k = sets «abaye» j ↔ k = j := by
  cases k <;> cases j <;> decide

theorem intermediate (k : Kind) :
    (sets «abaye» .putita < sets «abaye» k ∧ sets «abaye» k < sets «abaye» .wasp) ↔ k = .ant := by
  cases k <;> decide

end Talmud.AbayeCounts
