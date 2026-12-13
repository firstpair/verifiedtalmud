import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 35a:12-13. Rav Pappa asks how Rabbi Meir’s reported second-tithe ruling for matza gets the ownership premise.
MODEL: Compare the direct ownership requirement for dough with the proposed transfer to matza by the common word bread. Test exclusion for lack of ownership under that argument alone.
-/
namespace Talmud.BreadOwnershipAnalogy
open Catalog

def test (v w : Person) (o d t : Prop) := v=«rabbi-meir» ∧ w=«rav-pappa» ∧ (¬o ∧ d ∧ t)

theorem criterion (o d t : Prop) :
    (test «rabbi-meir» «rav-pappa» o d True ∧ ¬test «rabbi-meir» «rav-pappa» o d t) ↔ ¬o ∧ d ∧ ¬t := by
  simp [test,«rabbi-meir»,«rav-pappa»] at * <;> grind

theorem boundary (o d t : Prop) (q : test «rabbi-meir» «rav-pappa» o d t) :
    ¬test «rabbi-meir» «rav-pappa» True d t ∧ (¬o ∧ ¬test «rabbi-meir» «rav-pappa» o (¬d) t) := by
  simp [test,«rabbi-meir»,«rav-pappa»] at * <;> grind

end Talmud.BreadOwnershipAnalogy
