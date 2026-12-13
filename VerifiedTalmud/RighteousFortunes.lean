import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 10b:4-5. Naḥman bar Ḥisda and Rava differ over which comparison to the wicked marks a fortunate righteous person.
MODEL: Restrict the contrast to hardship versus prosperity in this world. Test the praise clauses only.
-/
namespace Talmud.RighteousFortunes
open Catalog

def test (v : Person) (righteous prosperity : Prop) := righteous ∧ (v=«rav-nahman-b-hisda» ∧ ¬prosperity ∨ v=«rava» ∧ prosperity)

theorem criterion (r p : Prop) :
    (test «rav-nahman-b-hisda» r p ∨ test «rava» r p) ↔ r := by
  simp [test,«rav-nahman-b-hisda»,«rava»] at * <;> grind

theorem boundary (r p : Prop) :
    (test «rav-nahman-b-hisda» r p ↔ test «rava» r p) ↔ ¬r := by
  simp [test,«rav-nahman-b-hisda»,«rava»] at * <;> grind

end Talmud.RighteousFortunes
