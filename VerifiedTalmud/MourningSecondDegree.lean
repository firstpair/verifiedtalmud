import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 20b:10-11. Akiva includes second-degree relatives generally. Shimon ben Elazar limits this to the paternal line specified, while the Sages require presence.
MODEL: Within second-degree cases let line mean father’s father or son’s son. Compare the presence test independently.
-/
namespace Talmud.MourningSecondDegree
open Catalog

def test (v : Person) (line : Prop) := v=«rabbi-akiva» ∨ v=«rabbi-shimon-b-elazar» ∧ line

theorem criterion (l : Prop) :
    test «rabbi-akiva» l ∧ ¬test «rabbi-shimon-b-elazar» l ↔ ¬l := by
  simp [test,«rabbi-akiva»,«rabbi-shimon-b-elazar»] at * <;> grind

theorem boundary (l h : Prop) :
    (test «rabbi-akiva» l ↔ h) ∧ ¬(test «rabbi-shimon-b-elazar» l ↔ h) ↔ h ∧ ¬l := by
  simp [test,«rabbi-akiva»,«rabbi-shimon-b-elazar»] at * <;> grind

end Talmud.MourningSecondDegree
