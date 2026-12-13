import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 28a:17-18. Rav Nahman reports Rav’s distinction between certain impurity for terumah and Temple entry liability.
MODEL: For the two ambiguous-status classes assume at least one reported indication. Distinguish the burn decision from the entry charge.
-/
namespace Talmud.TwoIndicationsTerumah
open Catalog

def test (v w : Person) (x r b e : Prop) := v=«rav-nachman-b-yaakov» ∧ w=«rav» ∧ ((x ∨ r) ∧ (b ↔ x ∧ r) ∧ ¬e)

theorem criterion (x r b e : Prop) (q : test «rav-nachman-b-yaakov» «rav» x r b e) :
    (b ↔ (x ↔ r)) ∧ ¬e := by
  simp [test,«rav-nachman-b-yaakov»,«rav»] at * <;> grind

theorem boundary (x r : Prop) (q : test «rav-nachman-b-yaakov» «rav» x r False False) :
    test «rav-nachman-b-yaakov» «rav» True True True False ∧ ¬test «rav-nachman-b-yaakov» «rav» (¬x) r False False := by
  simp [test,«rav-nachman-b-yaakov»,«rav»] at * <;> grind

end Talmud.TwoIndicationsTerumah
