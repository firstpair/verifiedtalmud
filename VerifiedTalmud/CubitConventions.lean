import VerifiedTalmud.Catalog
/-! 97a:12. COMPARISON Use ordinary building cubits, the golden altar and a vessel outside Meir’s exceptions. -/
namespace Talmud.CubitConventions
open Catalog

inductive Object where | ordinaryBuilding | goldAltar | table deriving DecidableEq
def hands (p : Person) (o : Object) : Nat :=
  match o with
  | .ordinaryBuilding => 6
  | .goldAltar => 5
  | .table => if p = «rabbi-meir» then 6 else 5

theorem test (o : Object) : hands «rabbi-meir» o ≠ hands «rabbi-yehudah-b-ilai» o ↔ o = .table := by
  cases o <;> decide

theorem linear (n : Nat) :
    n * hands «rabbi-meir» .table - n * hands «rabbi-yehudah-b-ilai» .table = n := by
  change n*6 - n*5 = n; omega

end Talmud.CubitConventions
