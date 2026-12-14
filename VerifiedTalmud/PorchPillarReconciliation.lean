import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 1:1:8. Rabbi Yaakov bar Aha reconciles the counts and transmits Rabbi Elazar’s public passage test.
MODEL: Use at least two pillars and keep the public traffic condition separate from the choice to count outer pillars. Model permission in the reported porch scenario.
-/
namespace Talmud.PorchPillarReconciliation
open Catalog

def test (v w : Person) (p c : Prop) (n i : Nat) := v=«rabbi-yaakov-b-acha» ∧ w=«rabbi-elazar-b-pedat» ∧ (2≤n ∧ ¬p ∧ ((c ∧ i=n) ∨ (¬c ∧ i+2=n)))

theorem criterion (p : Prop) (n : Nat) :
    test «rabbi-yaakov-b-acha» «rabbi-elazar-b-pedat» p False n 6 ∧ test «rabbi-yaakov-b-acha» «rabbi-elazar-b-pedat» p True n 8 ↔ ¬p ∧ n=8 := by
  simp [test,«rabbi-yaakov-b-acha»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (p c : Prop) (n i : Nat) (h : test «rabbi-yaakov-b-acha» «rabbi-elazar-b-pedat» p c n i) :
    test «rabbi-yaakov-b-acha» «rabbi-elazar-b-pedat» p True n n ∧ ¬test «rabbi-yaakov-b-acha» «rabbi-elazar-b-pedat» (¬p) c n i := by
  simp [test,«rabbi-yaakov-b-acha»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.PorchPillarReconciliation
