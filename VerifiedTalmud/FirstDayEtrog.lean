import VerifiedTalmud.Catalog

namespace Talmud.FirstDayEtrog
open Catalog
set_option autoImplicit false

/- Restrict to the leek-green disagreement, with a separate flag
   for another independent disqualifier from this list. Day is zero-based. -/
def rejected (p via : Person) (other : Prop) (day : Nat) :=
  via = «shmuel-(amora)» ∧ day = 0 ∧ (other ∨ p = «rabbi-yehudah-b-ilai»)

theorem visible (o : Prop) (d : Nat) :
    rejected «rabbi-yehudah-b-ilai» «shmuel-(amora)» o d ∧
      ¬rejected «rabbi-meir» «shmuel-(amora)» o d ↔ d = 0 ∧ ¬o := by
  have h : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [rejected,h]
  grind

theorem agreement (o : Prop) (d : Nat) :
    (rejected «rabbi-yehudah-b-ilai» «shmuel-(amora)» o d ↔
      rejected «rabbi-meir» «shmuel-(amora)» o d) ↔ d ≠ 0 ∨ o := by
  have h : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  simp [rejected,h]
  grind

theorem no_later_test (d : Nat) (hd : d > 0) (a b : Person) (o u : Prop) :
    (rejected a «shmuel-(amora)» o d ↔ rejected b «shmuel-(amora)» u d) ∧
      ¬rejected a «shmuel-(amora)» o d := by
  simp [rejected,Nat.ne_of_gt hd]

end Talmud.FirstDayEtrog
