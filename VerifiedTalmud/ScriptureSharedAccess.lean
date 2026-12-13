import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 1:5:6. Rabbi Uqba resists partition even of two Psalters because each reader visits the other volume.
MODEL: Model two willing owners. Let d denote duplicate titles, u select Uqba’s view and p permission to divide. Count a division as assigning exclusive copies, absent other access arrangements.
-/
namespace Talmud.ScriptureSharedAccess
open Catalog

def test (v : Person) (d u p : Prop) := v=«rebbi-uqba» ∧ ((p → d) ∧ (u → ¬p) ∧ (d ∧ ¬u → p))

theorem criterion (d p : Prop) :
    test «rebbi-uqba» d False p ∧ test «rebbi-uqba» d True p ↔ ¬d ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (d u : Prop) :
    test «rebbi-uqba» d u False ∧ test «rebbi-uqba» (¬d) u False ↔ u := by
  simp [test] at * <;> grind

end Talmud.ScriptureSharedAccess
