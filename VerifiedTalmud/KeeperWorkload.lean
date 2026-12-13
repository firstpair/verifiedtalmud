import VerifiedTalmud.Catalog

namespace Talmud.KeeperWorkload
open Catalog

/- SOURCE: Bava Metzia 28b:18–20.
MODELING: Take months as the number of days in the stated three months, assumed greater than thirty. Compare the paired reconciliations by relative effort for each animal class. -/

def keep (months : Nat) (days : Nat) (calves : Prop) (highEffort : Prop) := 30<months ∧ (calves ∧ ¬highEffort → days=months) ∧ (calves ∧ highEffort → days=30) ∧ (¬calves ∧ ¬highEffort → days=30) ∧ (¬calves ∧ highEffort → days=3)

theorem ambiguousMonth (months : Nat) (days : Nat) (calves : Prop) (highEffort : Prop) : keep months days calves highEffort → (days=30 ↔ (calves ↔ highEffort)) := by
  unfold keep at *
  grind

theorem effectOfEffort (months : Nat) (a b : Nat) (c : Prop) : keep months a c False → keep months b c True → b<a := by
  unfold keep
  by_cases h : c <;> simp [h] <;> grind

end Talmud.KeeperWorkload
