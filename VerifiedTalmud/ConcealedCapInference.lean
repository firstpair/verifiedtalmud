import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 6:1:5. Rabbi Shimon ben Elazar’s under-cap permission is aligned with Rabbi’s principle for concealed items.
MODEL: Model the shared implication only. Consider whether it would ground permission for two items. Do not infer that visible items are necessarily forbidden.
-/
namespace Talmud.ConcealedCapInference
open Catalog

def test (v w : Person) (h p : Prop) := v=«rabbi-shimon-b-elazar» ∧ w=«rabi» ∧ (h → p)

theorem criterion (h p : Prop) (q : test «rabbi-shimon-b-elazar» «rabi» h p) (k : ¬p) :
    ¬h ∧ test «rabbi-shimon-b-elazar» «rabi» h True := by
  simp [test,«rabbi-shimon-b-elazar»,«rabi»] at * <;> grind

theorem boundary (x y : Prop) :
    test «rabbi-shimon-b-elazar» «rabi» x False ∧ test «rabbi-shimon-b-elazar» «rabi» y False ↔ ¬(x ∨ y) := by
  simp [test,«rabbi-shimon-b-elazar»,«rabi»] at * <;> grind

end Talmud.ConcealedCapInference
