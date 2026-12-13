import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 59b:12-14. Rava compares two exits, first six then four or first four then six, followed by the remaining four.
MODEL: Count lambs deferred to a later gathering. Completion means that the final four take the six-lamb exit. No split final groups.
-/
namespace Talmud.LambExitOrder
open Catalog

def test (v : Person) (sixFirst complete : Bool) := if v=«rava» then (if sixFirst then 4 else 0)+(if complete then 0 else 4 : Nat) else 0

theorem order (c : Bool) :
    test «rava» true c=test «rava» false c+4 := by
  cases c <;> simp [test]

theorem ambiguous (s c : Bool) :
    test «rava» s c=4 ↔ s=c := by
  cases s <;> cases c <;> simp [test]

theorem extremes (s c : Bool) :
    (test «rava» s c=8 ↔ s=true ∧ c=false) ∧ (test «rava» s c=0 ↔ s=false ∧ c=true) := by
  cases s <;> cases c <;> simp [test]

end Talmud.LambExitOrder
