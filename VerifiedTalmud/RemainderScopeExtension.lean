import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 77b:10-13. The proposed restriction of Rabbi Yehoshua’s two-part requirement is challenged from meal offerings.
MODEL: Contrast the suggested animal-only scope with the broader reading of the cited rule. The permitting part and remainder are evaluated separately. No final resolution is assumed.
-/
namespace Talmud.RemainderScopeExtension
open Catalog

def test (v : Person) (e a r b : Prop) := v=«rabbi-yehoshua-b-hananyah» ∧ (b ∧ ((e ∨ a) → r))

theorem criterion (a r b : Prop) :
    test «rabbi-yehoshua-b-hananyah» False a r b ∧ ¬test «rabbi-yehoshua-b-hananyah» True a r b ↔ ¬a ∧ ¬r ∧ b := by
  simp [test] at * <;> grind

theorem boundary (e r b : Prop) :
    (test «rabbi-yehoshua-b-hananyah» e True r b ↔ test «rabbi-yehoshua-b-hananyah» e False r b) ↔ e ∨ r ∨ ¬b := by
  simp [test] at * <;> grind

end Talmud.RemainderScopeExtension
