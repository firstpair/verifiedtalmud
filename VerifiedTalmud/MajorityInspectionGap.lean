import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 11a:5-7. Rabbi Elazar’s proposed majority proof is challenged by an inspection leaving parts joined.
MODEL: Assume acceptance requires verification or majority reliance. Test whether absence of complete separation forces reliance.
-/
namespace Talmud.MajorityInspectionGap
open Catalog

def test (v : Person) (i m : Prop) := v=«rabbi-elazar-b-pedat» ∧ (i ∨ m)

theorem criterion (i m : Prop) (h : test «rabbi-elazar-b-pedat» i m) :
    (¬i → m) ∧ (¬m → i) := by
  simp [test] at * <;> grind

theorem boundary (i : Prop) :
    test «rabbi-elazar-b-pedat» i True ∧ (test «rabbi-elazar-b-pedat» i False ↔ i) := by
  simp [test] at * <;> grind

end Talmud.MajorityInspectionGap
