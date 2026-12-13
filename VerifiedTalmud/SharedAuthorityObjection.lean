import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nedarim 10:6:2. Rabbi Akiva challenges Rabbi Eliezer’s inference from no prior share to some prior authority by noting another claimant.
MODEL: Test a countermodel in which completion depends on absence of competing authority rather than increasing prior share. No resolution of the single-levir question.
-/
namespace Talmud.SharedAuthorityObjection
open Catalog

def test (v w : Person) (a c r : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ w=«rabbi-akiva» ∧ ((r ↔ ¬c) ∧ (c → a))

theorem criterion (a c : Prop) :
    test «rabbi-eliezer-b-hyrcanus» «rabbi-akiva» False False True ∧ test «rabbi-eliezer-b-hyrcanus» «rabbi-akiva» a c False ↔ a ∧ c := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

theorem boundary (a c r : Prop) (q : test «rabbi-eliezer-b-hyrcanus» «rabbi-akiva» a c r) (h : ¬a) :
    r ∧ ¬c := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

end Talmud.SharedAuthorityObjection
