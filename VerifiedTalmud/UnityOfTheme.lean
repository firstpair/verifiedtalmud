import VerifiedTalmud.Catalog

namespace Talmud.UnityOfTheme
open Catalog

/- SOURCE: Berakhot 49a:10–12.
MODELING: Represent several phrases grouped by common theme. Each merger reduces the number of themes by one. Only nonempty groupings are considered. -/

def valid (phrases : Nat) (merged : Nat) := merged<phrases ∧ phrases-merged=1

theorem sabbathFormula (merged : Nat) : valid 3 merged ↔ merged=2 := by
  unfold valid at *
  grind

theorem expansion (phrases : Nat) (merged : Nat) : valid phrases merged → ∀ extra d : Nat, valid (phrases+extra) (merged+d) ↔ extra=d := by
  unfold valid at *
  grind

end Talmud.UnityOfTheme
