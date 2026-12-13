import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Megillah 1:4:4. Rabbi Eleazar exemplifies the Purim restriction with even a sandal strap, followed by a general treasury rule.
MODEL: Compare Purim funds with ordinary funds before and after treasury receipt. Track only permission to redirect the funds, not eligibility of the recipient.
-/
namespace Talmud.CollectionDiversionTiming
open Catalog

def test (v : Person) (p t : Prop) := v=«rabbi-elazar-b-pedat» ∧ (¬p ∧ ¬t)

theorem criterion (p t : Prop) :
    test «rabbi-elazar-b-pedat» False t ∧ ¬test «rabbi-elazar-b-pedat» p t ↔ p ∧ ¬t := by
  simp [test] at * <;> grind

theorem boundary (p t : Prop)  :
    ¬test «rabbi-elazar-b-pedat» False t ∧ ¬test «rabbi-elazar-b-pedat» p False ↔ p ∧ t := by
  simp [test] at * <;> grind

end Talmud.CollectionDiversionTiming
