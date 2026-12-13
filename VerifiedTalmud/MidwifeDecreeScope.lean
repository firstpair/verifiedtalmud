import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 72a:3. The decree is explained to reach even Rabbi Yishmael’s position despite his difference with Rabbi Akiva.
MODEL: Contrast the underlying premises. Model an otherwise applicable case where the decree supplies a common outcome independently of the first view’s premise. No assertion of Torah impurity for the midwife.
-/
namespace Talmud.MidwifeDecreeScope
open Catalog

def test (v : Person) (c d : Prop) := c ∧ (v=«rabbi-akiva» ∨ v=«rabbi-yishmael-b-elisha» ∧ d)

theorem criterion (c d : Prop) :
    (test «rabbi-akiva» c d ↔ test «rabbi-yishmael-b-elisha» c d) ↔ (c → d) := by
  simp [test,«rabbi-akiva»,«rabbi-yishmael-b-elisha»] at * <;> grind

theorem boundary (c d k : Prop) :
    test «rabbi-yishmael-b-elisha» c (d ∨ k) ∧ ¬test «rabbi-yishmael-b-elisha» c d ↔ test «rabbi-akiva» c d ∧ ¬d ∧ k := by
  simp [test,«rabbi-akiva»,«rabbi-yishmael-b-elisha»] at * <;> grind

end Talmud.MidwifeDecreeScope
