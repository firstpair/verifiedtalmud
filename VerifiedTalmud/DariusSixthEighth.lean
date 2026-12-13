import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Rosh Hashanah 1:1:3. Rabbi Elazar reports a Nisan regnal year supported by the sixth and eighth months both in year two of Darius.
MODEL: Compare only Nisan and Tishrei boundaries. With no intervening extra cycle, the order of the two dates selects which boundary they cross. Preserve the proposed reversal.
-/
namespace Talmud.DariusSixthEighth
open Catalog

def test (v : Person) (n s : Prop) (x y : Nat) := v=«rabbi-elazar-b-pedat» ∧ (((n ↔ s) ∧ y=x ∨ (n ↔ ¬s) ∧ y=x+1))

theorem criterion (n s : Prop) :
    test «rabbi-elazar-b-pedat» n s 2 2 ↔ (n ↔ s) := by
  simp [test] at * <;> grind

theorem boundary (n s : Prop) (x y : Nat) (q : test «rabbi-elazar-b-pedat» n s x y) :
    test «rabbi-elazar-b-pedat» (¬n) (¬s) x y ∧ ¬test «rabbi-elazar-b-pedat» (¬n) s x y := by
  simp [test] at * <;> grind

end Talmud.DariusSixthEighth
