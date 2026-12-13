import VerifiedTalmud.Catalog
/-! 6:7:3. VERSIONS Three accounts of what Aquila removed. Keep disposal of the objects distinct from disposal of money. -/
namespace Talmud.AquilaDivision
open Catalog

inductive Reading where | price | share | objects deriving DecidableEq
def money (who : Person) (r : Reading) (price part : Nat) : Option Nat :=
  if who ≠ «aquilas» then none else match r with
  | .price => some price | .share => some part | .objects => none

theorem distinguish (p s : Nat) (h : s < p) (x y : Reading) :
    money «aquilas» x p s = money «aquilas» y p s ↔ x = y := by
  cases x <;> cases y <;> simp [money] <;> omega

theorem nonmonetary (p s : Nat) (x : Reading) :
    money «aquilas» x p s = none ↔ x = .objects := by
  cases x <;> simp [money]

theorem collapse (p s : Nat) :
    money «aquilas» .price p s = money «aquilas» .share p s ↔ p = s := by simp [money]

end Talmud.AquilaDivision
