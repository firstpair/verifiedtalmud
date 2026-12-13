import VerifiedTalmud.Catalog

namespace Talmud.SupperContinuity
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 8:4:3.
MODELING: Compare the two group-continuity readings before the subsequent Huna and Zeira discussion. Use remaining members in each group under the assumption of otherwise sufficient portions. -/

def retained (p : Person) old (added : Nat) :=
 (p=«rabbi-yehudah-b-ilai» ∧ (0<old ∧ 0<added)) ∨ (p=«rabbi-yose-b-chalafta» ∧ (0<old+added))

theorem contrast old (added : Nat) : retained «rabbi-yose-b-chalafta» old added ∧ ¬retained «rabbi-yehudah-b-ilai» old added ↔ (old=0 ∧ 0<added) ∨ (added=0 ∧ 0<old) := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold retained; grind

theorem intersection old (added : Nat) : (0<added → (retained «rabbi-yehudah-b-ilai» old added ∧ retained «rabbi-yose-b-chalafta» old added ↔ 0<old)) := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold retained; grind

end Talmud.SupperContinuity
