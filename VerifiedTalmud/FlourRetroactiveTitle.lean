import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 2:1:3. Rabbi Akiva challenges Rabbi Eliezer with flour found on entry and a later objection invokes earlier title.
MODEL: Use growth before entry, liability now and absence of retroactive inheritance to test the proposed counterexample to permanent exemption. Keep acceptance of the reply open.
-/
namespace Talmud.FlourRetroactiveTitle
open Catalog

def test (v w : Person) (b l r : Prop) := v=«rabbi-akiva» ∧ w=«rabbi-eliezer-b-hyrcanus» ∧ (b ∧ l ∧ ¬r)

theorem criterion (b l : Prop) :
    test «rabbi-akiva» «rabbi-eliezer-b-hyrcanus» b l False ∧ ¬test «rabbi-akiva» «rabbi-eliezer-b-hyrcanus» b l True ↔ b ∧ l := by
  simp [test,«rabbi-akiva»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (b l r : Prop) (h : test «rabbi-akiva» «rabbi-eliezer-b-hyrcanus» b l r) :
    ¬(b ∧ ¬r → ¬l) ∧ ¬test «rabbi-akiva» «rabbi-eliezer-b-hyrcanus» b l (¬r) := by
  simp [test,«rabbi-akiva»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.FlourRetroactiveTitle
