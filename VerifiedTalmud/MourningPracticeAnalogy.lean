import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 27a:7-9. Rabbah objects to a new use of a bed for a mourner and Rav Ashi cites changed meal practice.
MODEL: Test a general inference from lack of prior practice to prohibition during mourning against a counterexample where the practice changes.
-/
namespace Talmud.MourningPracticeAnalogy
open Catalog

def test (v w : Person) (p e m : Prop) := v=«rabbah-b-nachmani» ∧ w=«rav-ashi» ∧ ((p → ¬e) ∧ (m → e))

theorem criterion (p m : Prop) :
    test «rabbah-b-nachmani» «rav-ashi» p False m ∨ test «rabbah-b-nachmani» «rav-ashi» p True m ↔ ¬(p ∧ m) := by
  simp [test,«rabbah-b-nachmani»,«rav-ashi»] at * <;> grind

theorem boundary (p e : Prop) (q : test «rabbah-b-nachmani» «rav-ashi» p e True) :
    ¬p ∧ e ∧ test «rabbah-b-nachmani» «rav-ashi» False (¬e) False := by
  simp [test,«rabbah-b-nachmani»,«rav-ashi»] at * <;> grind

end Talmud.MourningPracticeAnalogy
