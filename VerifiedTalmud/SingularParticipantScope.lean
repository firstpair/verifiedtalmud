import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 29b:15-16. Rabbi Yohanan attributes the restrictive participant reading to Rabbi Elazar son of Rabbi Shimon.
MODEL: Test the single-person condition on two acts with a possible shared participant, counting distinct persons over both. No exclusive attribution beyond this report.
-/
namespace Talmud.SingularParticipantScope
open Catalog

def test (v w : Person) (a b j : Nat) := v=«rabbi-yochanan-b-napacha» ∧ w=«rabbi-elazar-b-shimon» ∧ (a=1 ∧ b=1 ∧ j≤a ∧ j≤b)

theorem criterion (a b j : Nat) (q : test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-shimon» a b j) :
    (a+b-j=1 ↔ j=1) ∧ (a+b-j=2 ↔ j=0) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-shimon»] at * <;> grind

theorem boundary (a b j : Nat) (q : test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-shimon» a b j) :
    test «rabbi-yochanan-b-napacha» «rabbi-elazar-b-shimon» a (a+b-j) j ↔ j>0 := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-shimon»] at * <;> grind

end Talmud.SingularParticipantScope
