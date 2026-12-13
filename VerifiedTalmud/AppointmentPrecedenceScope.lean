import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 3:5:13. Rabbi Simon invokes Judah’s precedence and the answer distinguishes leadership in war from appointments.
MODEL: Compare extending the cited priority with limiting it to its original context. The second priority flag marks a royal counselor and the first marks the Judah claim. This tests grounds for preference only.
-/
namespace Talmud.AppointmentPrecedenceScope
open Catalog

def test (v : Person) (u j r : Prop) := v=«rabbi-simon» ∧ ((u ∧ j ∨ ¬u ∧ r))

theorem criterion (j r : Prop) :
    test «rabbi-simon» True j r ∧ ¬test «rabbi-simon» False j r ↔ j ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (j r : Prop) :
    ((test «rabbi-simon» True j r ↔ test «rabbi-simon» False j r) ↔ (j ↔ r)) := by
  simp [test] at * <;> grind

end Talmud.AppointmentPrecedenceScope
