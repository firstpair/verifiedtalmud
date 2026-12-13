import VerifiedTalmud.Catalog

namespace Talmud.AwaitingUnion
open Catalog

/- SOURCE: Sotah 24a:11–12.
MODELING: Restrict to the two pre-marriage statuses in the cited comparison. Test inclusion of the waiting widow versus exclusion of both categories. The full-marriage branch is a common baseline. -/

def awaitingUnion (p : Person) (married : Prop) (waiting : Prop) :=
 (p=«rabbi-yoshiah» ∧ (married ∨ waiting)) ∨ (p=«rabbi-yonatan» ∧ (married))

theorem contrast (married : Prop) (waiting : Prop) : awaitingUnion «rabbi-yoshiah» married waiting ∧ ¬awaitingUnion «rabbi-yonatan» married waiting ↔ waiting ∧ ¬married := by
  have ne : «rabbi-yoshiah» ≠ «rabbi-yonatan» := by decide
  unfold awaitingUnion; grind

theorem intersection (married : Prop) (waiting : Prop) : ¬awaitingUnion «rabbi-yoshiah» married waiting ∧ ¬awaitingUnion «rabbi-yonatan» married waiting ↔ ¬married ∧ ¬waiting := by
  have ne : «rabbi-yoshiah» ≠ «rabbi-yonatan» := by decide
  unfold awaitingUnion; grind

end Talmud.AwaitingUnion
