import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 43a:13. Rav Naḥman draws an a fortiori inference from Rabbi Eliezer’s mixture ruling to imperfect leaven on its own.
MODEL: Model only whether a prohibition applies. Distinguish the explicit ruling from the proposed monotonicity bridge.
-/
namespace Talmud.LeavenComparison
open Catalog

def test (v : Person) (mixed imperfect : Prop) := mixed ∧ (v=«rabbi-eliezer-b-hyrcanus» ∨ (mixed → imperfect))

theorem gap (m i : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» m i ∧ ¬test «rav-nachman-b-yaakov» m i) ↔ m ∧ ¬i := by
  simp [test,«rav-nachman-b-yaakov»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem necessity (m i : Prop) (h : test «rabbi-eliezer-b-hyrcanus» m i) :
    test «rav-nachman-b-yaakov» m i ↔ i := by
  simp [test,«rav-nachman-b-yaakov»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.LeavenComparison
