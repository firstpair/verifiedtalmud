import VerifiedTalmud.Catalog
/-! 15a:2–3. COUNTEREXAMPLE Two bowls, one impure. True denotes treatment in impurity. -/
namespace Talmud.DividedIncenseBowls
open Catalog

def treat (p : Option Person) (left right : Bool) :=
  if p = some «rabbi-yehudah-b-ilai» then (left || right, left || right) else (left,right)

theorem mixed (a b : Bool) :
    treat (some «rabbi-yehudah-b-ilai») a b ≠ treat none a b ↔ a ≠ b := by cases a <;> cases b <;> decide

theorem symmetry (a b : Bool) :
    treat (some «rabbi-yehudah-b-ilai») a b = treat (some «rabbi-yehudah-b-ilai») b a ∧
    (treat none a b = treat none b a ↔ a = b) := by cases a <;> cases b <;> decide

end Talmud.DividedIncenseBowls
