import VerifiedTalmud.Catalog

namespace Talmud.GroomsmanDays
open Catalog

/- SOURCE: Sanhedrin 29a:4–5.
MODELING: Read the second transmission as release from the first day after the wedding. Number the wedding day zero and the seven feast days zero through six, counting only this ground of witness disqualification. -/

def excluded (p : Person) (day : Nat) :=
 (p=rav ∧ (day<7)) ∨ (p=rava ∧ (day=0))

theorem contrast (day : Nat) : excluded rav day ∧ ¬excluded rava day ↔ 1≤day ∧ day≤6 := by
  have ne : rav ≠ rava := by decide
  unfold excluded; grind

theorem intersection (day : Nat) : ¬excluded rava day ∧ ¬excluded rav day ↔ 7≤day := by
  have ne : rav ≠ rava := by decide
  unfold excluded; grind

end Talmud.GroomsmanDays
