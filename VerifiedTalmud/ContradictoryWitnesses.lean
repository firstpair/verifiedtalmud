import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 118a:5. Rabbi Elazar can identify the anonymous restriction with Rabbi Meir against the unresolved objection.
MODEL: Model separate two-report cases for either group of witnesses by one common test. Track only the bar due to contradiction. Two denials are not grounds for remarriage.
-/
namespace Talmud.ContradictoryWitnesses
open Catalog

def test (v w : Person) (a b : Nat) := v=«rabbi-elazar-b-pedat» ∧ w=«rabbi-meir» ∧ (a+b=2 ∧ 0<a ∧ 0<b)

theorem criterion (a b : Nat) :
    test «rabbi-elazar-b-pedat» «rabbi-meir» a b ↔ a=1 ∧ b=1 := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-meir»] at * <;> grind

theorem boundary (a b : Nat) (_h : a+b=2) (q : 0<a) :
    ¬test «rabbi-elazar-b-pedat» «rabbi-meir» a b ↔ a=2 := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-meir»] at * <;> grind

end Talmud.ContradictoryWitnesses
