import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 9:2:10. Rabbi limits the floating-doubt exception to a creeping creature and treats a corpse as stationary.
MODEL: Among these two categories alone, let f indicate physical floating, c corpse, x treatment as stationary and p relief by this exception. No claim about actual purity from other grounds.
-/
namespace Talmud.FloatingDoubtLimit
open Catalog

def test (v : Person) (f c x p : Prop) := v=«rabi» ∧ ((x ↔ ¬f ∨ c) ∧ (p ↔ f ∧ ¬x))

theorem criterion (f c x p : Prop) (q : test «rabi» f c x p) :
    (p ↔ ¬x) ∧ (p → ¬c) := by
  simp [test] at * <;> grind

theorem boundary (c x p : Prop) :
    test «rabi» True c x p ∧ test «rabi» False c x p ↔ c ∧ x ∧ ¬p := by
  simp [test] at * <;> grind

end Talmud.FloatingDoubtLimit
