import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 5:2:7. Rabbi Yohanan’s two rulings distinguish mixed purpose from a mixed intended group of eaters.
MODEL: Compare the final explanation only. With correct starting intent the two later adverse intentions affect validity differently. Flags p and e select the purpose defect and the eater defect, exactly one per comparison. Predicted validity is r.
-/
namespace Talmud.MixedIntentComponents
open Catalog

def test (v : Person) (p e r : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (¬(p ↔ e) ∧ (p → ¬r) ∧ (e → r))

theorem criterion (p e r : Prop) (q : test «rabbi-yochanan-b-napacha» p e r) :
    test «rabbi-yochanan-b-napacha» e p (¬r) ∧ ¬test «rabbi-yochanan-b-napacha» e p r := by
  simp [test] at * <;> grind

theorem boundary (p e r : Prop) (q : test «rabbi-yochanan-b-napacha» p e r) :
    (r ↔ e) ∧ (¬r ↔ p) := by
  simp [test] at * <;> grind

end Talmud.MixedIntentComponents
