import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 2:1:14. The report from Rav and Rabbi Elazar’s transmission differ on unintended immersion for the household.
MODEL: Compare household and sacred-purity uses. The first flag indicates intention, held sufficient on this issue alone.
-/
namespace Talmud.ImmersionPurposeSplit
open Catalog

def test (v : Person) (i p : Prop) := v=«rav» ∧ (i ∨ ¬p) ∨ v=«rabbi-elazar-b-pedat» ∧ i

theorem criterion (i p : Prop) :
    test «rav» i p ∧ ¬test «rabbi-elazar-b-pedat» i p ↔ ¬i ∧ ¬p := by
  simp [test,«rav»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (i : Prop) :
    test «rav» i True ↔ test «rabbi-elazar-b-pedat» i False ∧ test «rabbi-elazar-b-pedat» i True := by
  simp [test,«rav»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.ImmersionPurposeSplit
