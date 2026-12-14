import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 10:2:2. A danger-based reading of the infant case is challenged and then limited to a permitted alternative.
MODEL: Keep the unnamed interlocutors separate. Test whether danger by itself forces the questioned method when another route is available and sufficient. No practical emergency guidance.
-/
namespace Talmud.PermittedRouteObjection
open Catalog

def test (d p f : Prop) := (d ∧ ¬p → f) ∧ (p → ¬f)

theorem criterion (d p f : Prop) (h : test d p f) (q : d) :
    (¬f ↔ p) ∧ ¬test d p (¬f) := by
  simp [test] at * <;> grind

theorem boundary (d p : Prop) :
    test d p True ∧ test d p False ↔ ¬d ∧ ¬p := by
  simp [test] at * <;> grind

end Talmud.PermittedRouteObjection
