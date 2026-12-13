import VerifiedTalmud.Catalog

namespace Talmud.SurplusWork
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 11:4:1.
MODELING: Akiva and Yohanan ben Nuri recommend annulment on different grounds. Use a possible output level against the required minimum and a separate possibility of divorce followed by attempted return. These are reasons for caution, not predictions. -/

def reason (p : Person) (quota possible : Nat) (returnRisk : Prop) :=
  (p=Person.akiva ∧ possible>quota) ∨ (p=«rabbi-yohanan-b-nuri» ∧ returnRisk)

theorem agreement (q n : Nat) (r : Prop) :
    (reason Person.akiva q n r ↔ reason «rabbi-yohanan-b-nuri» q n r) ↔ (q<n ↔ r) := by
  have h : Person.akiva ≠ «rabbi-yohanan-b-nuri» := by decide
  simp [reason,h,Ne.symm h]

theorem crossover (q n k : Nat) (r : Prop) :
    (¬reason Person.akiva q n r ∧ reason Person.akiva q (n+k) r) ↔
    n≤q ∧ q-n<k := by
  have h : Person.akiva ≠ «rabbi-yohanan-b-nuri» := by decide
  simp [reason,h]
  omega

theorem independent (q n k : Nat) (r : Prop) :
    reason «rabbi-yohanan-b-nuri» q n r ↔ reason «rabbi-yohanan-b-nuri» q (n+k) r := by
  have h : «rabbi-yohanan-b-nuri» ≠ Person.akiva := by decide
  simp [reason,h]

end Talmud.SurplusWork
