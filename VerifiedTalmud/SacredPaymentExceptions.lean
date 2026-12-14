import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 3:1:12. Reish Lakish’s explanation contrasts an exception to general testimony law with the monetary exception for inadvertent eating.
MODEL: Record whether an exception prescribes monetary redress rather than the ordinary route. The testimony example is the quoted nonmonetary contrast only, without generalizing to all witness cases.
-/
namespace Talmud.SacredPaymentExceptions
open Catalog

def test (v : Person) (t e b : Prop) := v=«rabbi-shimon-b-lakish» ∧ (((t → ¬b) ∧ (e → b)))

theorem criterion (t e b : Prop) (h : test «rabbi-shimon-b-lakish» t e b) :
    ¬(t ∧ e) ∧ (test «rabbi-shimon-b-lakish» t e (¬b) ↔ ¬t ∧ ¬e) := by
  simp [test] at * <;> grind

theorem boundary (t e : Prop) :
    (test «rabbi-shimon-b-lakish» t e True ∨ test «rabbi-shimon-b-lakish» t e False) ↔ ¬(t ∧ e) := by
  simp [test] at * <;> grind

end Talmud.SacredPaymentExceptions
