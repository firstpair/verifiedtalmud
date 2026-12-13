import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 6:6:6. Rabbi Abba bar Zavda reports a proposal to abolish the fast. Rabbi Elazar narrows the report to a ninth of Av displaced by Shabbat.
MODEL: Count cancellations under the rival descriptions in a sample of ordinary and displaced occurrences. Neither is the accepted decision to defer a displaced fast by one day.
-/
namespace Talmud.NinthOfAvCorrection
open Catalog

def test (v : Person) (ordinary displaced cancellations : Nat) := v=«rebbi-abba-b-zavida» ∧ cancellations=ordinary+displaced ∨ v=«rabbi-elazar-b-pedat» ∧ cancellations=displaced

theorem criterion (o d a b : Nat) (h : test «rebbi-abba-b-zavida» o d a) (k : test «rabbi-elazar-b-pedat» o d b) :
    a-b=o ∧ (a=b ↔ o=0) := by
  simp [test,«rebbi-abba-b-zavida»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (o d a b : Nat) (h : test «rebbi-abba-b-zavida» o d a) (k : test «rabbi-elazar-b-pedat» o d b) :
    (b=0 ∧ a>0) ↔ d=0 ∧ o>0 := by
  simp [test,«rebbi-abba-b-zavida»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.NinthOfAvCorrection
