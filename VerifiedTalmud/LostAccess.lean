import VerifiedTalmud.Catalog

namespace Talmud.LostAccess
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 13:7:1–2.
MODELING: Compare only the proposed scope of the dispute over the lost route. Use one and four surrounding owners, not intermediate counts or Joshua’s separate exit stipulation. -/

def applies (p : Person) (owners : Nat) :=
 (p=«rabbi-yose-b-chanina» ∧ (owners=4)) ∨ (p=«shmuel-(amora)» ∧ (owners=1 ∨ owners=4))

theorem contrast (owners : Nat) : applies «shmuel-(amora)» owners ∧ ¬applies «rabbi-yose-b-chanina» owners ↔ owners=1 := by
  have ne : «rabbi-yose-b-chanina» ≠ «shmuel-(amora)» := by decide
  unfold applies; grind

theorem intersection (owners : Nat) : applies «rabbi-yose-b-chanina» owners ∧ applies «shmuel-(amora)» owners ↔ owners=4 := by
  have ne : «rabbi-yose-b-chanina» ≠ «shmuel-(amora)» := by decide
  unfold applies; grind

end Talmud.LostAccess
