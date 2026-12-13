import VerifiedTalmud.Catalog
/-! 55a:3. In the stated comparison, purity of the contents is evaluated for a box in flight or placed over the same source. -/
namespace Talmud.AloftBox
open Catalog

inductive State where | thrown | placed deriving DecidableEq
def protectedBy (p : Person) (s : State) (items : List Nat) :=
  if p = «rabbi-yose-b-yehudah» ∧ s = .placed then items else []
theorem detect (x : Nat) (xs : List Nat) (s : State) :
    protectedBy «rabbi-yose-b-yehudah» s (x::xs) ≠ [] ↔ s = .placed := by
  cases s <;> simp [protectedBy]
theorem allOrNone (xs : List Nat) :
    (protectedBy «rabbi-yose-b-yehudah» .placed xs).length = (protectedBy «rabbi-yose-b-yehudah» .thrown xs).length + xs.length := by
  simp [protectedBy]

end Talmud.AloftBox
