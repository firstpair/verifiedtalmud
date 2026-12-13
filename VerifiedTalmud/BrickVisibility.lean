import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 4:3:7. Bar Kappara distinguishes visibility of the brick before redemption from its absence afterward.
MODEL: Use a single transition point for the homiletic image, not physical observation.
-/
namespace Talmud.BrickVisibility
open Catalog

def test (v : Person) (r t : Nat) := v=«bar-kappara» ∧ (t<r)

theorem criterion (r a b : Nat) :
    test «bar-kappara» r a ∧ ¬test «bar-kappara» r b ↔ a<r ∧ r≤b := by
  simp [test] at * <;> grind

theorem boundary (r a b : Nat) (h : test «bar-kappara» r a) (q : ¬test «bar-kappara» r b) :
    a+1=b → r=b := by
  simp [test] at * <;> grind

end Talmud.BrickVisibility
