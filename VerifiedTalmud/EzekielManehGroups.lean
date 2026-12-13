import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 90a:9. Rav Hisda traces Shmuel’s inference to Ezekiel’s partition of the maneh.
MODEL: Keep the three groups as twenty, twenty-five and fifteen shekels at twenty gerah per shekel. Use the verse’s units alone.
-/
namespace Talmud.EzekielManehGroups
open Catalog

def test (v w : Person) (s m g : Nat) := v=«rav-chisda» ∧ w=«shmuel-(amora)» ∧ (s=20+25+15 ∧ m=20*s ∧ g=20*15)

theorem criterion (s m g : Nat) (h : test «rav-chisda» «shmuel-(amora)» s m g) :
    m=1200 ∧ 4*g=m := by
  simp [test,«rav-chisda»,«shmuel-(amora)»] at * <;> grind

theorem boundary (s m g x : Nat) (h : test «rav-chisda» «shmuel-(amora)» s m g) :
    m=20*x+g ↔ x=45 := by
  simp [test,«rav-chisda»,«shmuel-(amora)»] at * <;> grind

end Talmud.EzekielManehGroups
