import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 52b:4. Rav explains why the original impurity setting reverses stringency. See Shmuel's comparison at :1.
MODEL: Only the missing vertebrae test. True means a restrictive outcome in the chosen domain.
-/
namespace Talmud.DeficiencyPolarity
open Catalog

def strict (v : Person) (impurity : Bool) (n threshold : Nat) :=
  v=«rav» ∧ if impurity then n<threshold else threshold≤n

theorem reverse (n t : Nat) :
    strict «rav» true n t ↔ ¬strict «rav» false n t := by
  simp [strict]

theorem isolate (n : Nat) :
    (strict «rav» true n 2 ∧ strict «rav» false n 1) ↔ n=1 := by
  simp [strict]; omega

end Talmud.DeficiencyPolarity
